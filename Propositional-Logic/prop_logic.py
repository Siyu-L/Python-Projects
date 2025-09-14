
import itertools
from itertools import combinations

############################################################
# Section 1: Propositional Logic
############################################################

class Expr(object):
    def __hash__(self):
        return hash((type(self).__name__, self.hashable))

class Atom(Expr):
    def __init__(self, name):
        self.name = name
        self.hashable = name

    def __hash__(self):
        return super().__hash__()

    def __eq__(self, other):
        return isinstance(other, Atom) and self.name == other.name
    
    def __repr__(self):
        return f"Atom({self.name})"
    
    def atom_names(self):
        return {self.name}
    
    def evaluate(self, assignment):
        return assignment[self.name]

    def to_cnf(self):
        return self

class Not(Expr):
    def __init__(self, arg):
        self.arg = arg
        self.hashable = arg

    def __hash__(self):
        return super().__hash__()

    def __eq__(self, other):
        return isinstance(other, Not) and self.arg == other.arg
    
    def __repr__(self):
        return f"Not({self.arg})"
    
    def atom_names(self):
        return self.arg.atom_names()
    
    def evaluate(self, assignment):
        return not self.arg.evaluate(assignment)

    def to_cnf(self):
        if isinstance(self.arg, Atom):
            return self
        if isinstance(self.arg, Not): 
            # if self.arg is Not(a), then self.arg.arg is a
            return self.arg.arg.to_cnf()
        if isinstance(self.arg, And):
            # not(a and b) = (not a or not b)
            return Or(*map(Not, self.arg.conjuncts)).to_cnf()
        if isinstance(self.arg, Or):
            # not(a or b) = (not a and not b)
            return And(*map(Not, self.arg.disjuncts)).to_cnf()
        if isinstance(self.arg, (Implies, Iff)):
            # convert Implies or Iff to logical equivalent in Not, Or, and And
            #   that is exactly CNF, so apply Not to that and then get CNF again
            return Not(self.arg.to_cnf()).to_cnf()
        else:
            raise TypeError()

class And(Expr):
    def __init__(self, *conjuncts):
        self.conjuncts = frozenset(conjuncts)
        self.hashable = self.conjuncts

    def __hash__(self):
        return super().__hash__()

    def __eq__(self, other):
        return isinstance(other, And) and self.conjuncts == other.conjuncts
    
    def __repr__(self):
        output = {s for s in self.conjuncts}
        return f"And({output})"
    
    def atom_names(self):
        atoms = [a.atom_names() for a in self.conjuncts]
        result = set()
        for a in atoms:
            result |= a
        return result        

    def evaluate(self, assignment):
        # only true if every atom in conjunction is true
        eval = [e.evaluate(assignment) for e in self.conjuncts]
        for e in eval:
            if e == False:
                return False
        return True
    
    def to_cnf(self):
        conjuncts = set()
        for c in self.conjuncts:
            cnf_c = c.to_cnf()
            # flatten nested And
            if isinstance(cnf_c, And):
                conjuncts |= cnf_c.conjuncts
            # if expression is literal or Or, keep as clause since And(clauses) is valid CNF
            else:
                conjuncts.add(cnf_c)
        # if only one clause in set, return the cluase
        if len(conjuncts)== 1:
            return list(conjuncts)[0]
        # if more than one clause in this set, return And(*conjuncts)
        else:
            return And(*conjuncts)

class Or(Expr):
    def __init__(self, *disjuncts):
        self.disjuncts = frozenset(disjuncts)
        self.hashable = self.disjuncts
    
    def __hash__(self):
        return super().__hash__()

    def __eq__(self, other):
        return isinstance(other, Or) and self.disjuncts == other.disjuncts
    
    def __repr__(self):
        output = {s for s in self.disjuncts}
        return f"Or({output})"
    
    def atom_names(self):
        atoms = [a.atom_names() for a in self.disjuncts]
        result = set()
        for a in atoms:
            result |= a
        return result        

    def evaluate(self, assignment):
        # true if any atom in disjunction is true
        eval = [e.evaluate(assignment) for e in self.disjuncts]
        for e in eval:
            if e == True:
                return True
        return False

    def to_cnf(self):
        # list of each subexpression's CNF result (sets)
        disjunct_set = []
        for d in self.disjuncts:
            cnf_d = d.to_cnf()
            # if And is present, prepare for distribution by adding it as a clause
            if isinstance(cnf_d, And):
                disjunct_set.append(cnf_d.conjuncts)
            # if Or is present, flatten it by extending with subdisjunct
            elif isinstance(cnf_d, Or):
                disjunct_set.extend([{d} for d in cnf_d.disjuncts])
            # if expression is literal/anything else, just append to disjunct_set
            else:
                disjunct_set.append({cnf_d})

        # Case 1: only one disjunct set, return the single literal or the Or of literals
        if len(disjunct_set) == 1:
            disjuncts = disjunct_set[0] # disjuncts = set of literals
            if len(disjuncts == 1): # only one literal in set
                return list(disjuncts)[0]
            else: # multiple literals, return the Or of all of them
                return Or(*disjuncts)
        # Case 2: all disjunct sets are single literals, flatten and then return
        elif all(len(e) == 1 for e in disjunct_set):
            disjuncts = set()
            for d in disjunct_set: # combine all disjunct sets into one set
                disjuncts |= d
            return Or(*disjuncts)
        # Case 3: And present, apply distributive law
        # Distribution Law: A or (B and C) = (A or B) and (A or C)
        #   A or (B and C) or (D and E) = (A or B or D) and (A or B or E) and (A or C or D) and (A or C or E)
        #   The resulting disjunctions are cartesian products of each literal
        else:
            disjuncts = itertools.product(*disjunct_set)
            # Wrap each of the literals in Or class, i.e. (A or B or D) represented as Or(A,B,D)
            # Return the And of all those disjunctions, i.e. (A or B or D) and (A or B or E) represented by And(Or(A, B, D), Or(A,B,E))
            return And(*(Or(*clauses) for clauses in disjuncts)).to_cnf()


class Implies(Expr):
    def __init__(self, left, right):
        self.left = left
        self.right = right
        self.hashable = (left, right)
    
    def __hash__(self):
        return super().__hash__()

    def __eq__(self, other):
        return isinstance(other, Implies) and self.left == other.left and self.right == other.right
    
    def __repr__(self):
        return f"Implies({self.left, self.right})"
    
    def atom_names(self):
        return self.left.atom_names() | self.right.atom_names()
    
    def evaluate(self, assignment):
        # (left => right) = (not left or right)
        return (not self.left.evaluate(assignment) or self.right.evaluate(assignment))
        
    
    def to_cnf(self):
        # (left => right) = (not left or right)
        return Or(Not(self.left), self.right).to_cnf()        

class Iff(Expr):
    def __init__(self, left, right):
        self.left = left
        self.right = right
        self.hashable = (left, right)
    
    def __hash__(self):
        return super().__hash__()

    
    def __eq__(self, other):
        return isinstance(other, Iff) and ((self.left == other.left and self.right == other.right) or (self.left == other.right and self.right == other.left)) 
    
    def __repr__(self):
        return f"Iff({self.left, self.right})"
    
    def atom_names(self):
        return self.left.atom_names() | self.right.atom_names()
    
    def evaluate(self, assignment):
        # iff true only if left = right
        return self.left.evaluate(assignment) == self.right.evaluate(assignment)
        
    
    def to_cnf(self):
        # (a <=> b) = ((a => b) and (b => a))
        # the And of CNF expressions is valid CNF, but needs to be flattened in case of nested Ands
        return And(Implies(self.left, self.right), Implies(self.right, self.left)).to_cnf()

def satisfying_assignments(expr):
    input = list(expr.atom_names())
    n = len(input)
    # all combinations of True and False of length n
    combs = itertools.product([True, False], repeat=n)
    
    for c in combs: # each possible combination
        # create assignment for current combination
        assign = {input[i]: c[i] for i in range(n)}
        if expr.evaluate(assign):
            yield assign

# resolves expr1 and expr2, assumes both are in cnf form
def resolve(expr1, expr2):
    # it is not possible for expressions to be And
    #   therefore, get all the literals of each expression
    literals1 = set()
    literals2 = set()
    if isinstance(expr1, Or):
        literals1 = expr1.disjuncts
    else:
        literals1 = {expr1}
    
    if isinstance(expr2, Or):
        literals2 = expr2.disjuncts
    else:
        literals2 = {expr2}

    resolvents = set()
    # remove a complementary pair and join the rest
    # for each possible pair of literals
    for l1 in literals1:
        for l2 in literals2:
            # if they are complement
            if (isinstance(l1, Not) and l1.arg == l2) or (isinstance(l2, Not) and l2.arg == l1):
                new_clause = (literals1 - {l1}) | (literals2 - {l2})
                # if new_clause is empty
                if len(new_clause) == 0:
                    return None
                # if new clause only has one literal
                elif len(new_clause) == 1:
                    resolvents |= new_clause
                # if new clause has more than one literal
                else:
                    resolvents |= {Or(*new_clause)}
    return resolvents


class KnowledgeBase(object):
    def __init__(self):
        self.facts = set()

    def get_facts(self):
        return self.facts
    
    def tell(self, expr):
        cnf_expr = expr.to_cnf()
        # want knowledge base to be collection of literals/clauses, so need to flatten And
        if isinstance(cnf_expr, And):
            self.facts |= cnf_expr.conjuncts
        else:
            self.facts |= {cnf_expr}

    def ask(self, expr):
        # add not expr to new KB, make sure original KB is not changed
        #   KB should be in the form of And(fact1, fact2, ...), which is CNF
        negated_q = Not(expr).to_cnf()
        # new_KB = And(*self.facts, negated_q).to_cnf()
        facts = self.facts | {negated_q}

        new_clauses = set([negated_q])
        resolved_pairs = set()


        # begin resolution loop
        while True:
            next_new_clauses = set()
            for expr1 in new_clauses:
                for expr2 in facts:
                    if(expr1, expr2) in resolved_pairs or (expr2, expr1) in resolved_pairs:
                        continue
                    resolved_pairs.add((expr1, expr2))

                    resolvents = resolve(expr1, expr2)
                    
                    # if new clause is empty clause, return True
                    if None in resolvents:
                        return True
                    
                    for r in resolvents:
                        if r not in facts:
                            next_new_clauses.add(r)

            # if no new clauses are produced, return False
            if not next_new_clauses:
                return False
            # store all new clauses for next round of resolution
            facts |= new_clauses
            new_clauses |= next_new_clauses




############################################################
# Section 2: Logic Puzzles
############################################################

# Puzzle 1

# Populate the knowledge base using statements of the form kb1.tell(...)
kb1 = KnowledgeBase()
kb1.tell(Implies(Atom("mythical"), Not(Atom("mortal"))))
kb1.tell(Implies(Not(Atom("mythical")), And(Atom("mortal"), Atom("mammal"))))
kb1.tell(Implies(Or(Not(Atom("mortal")), Atom("mammal")), Atom("horned")))
kb1.tell(Implies(Atom("horned"), Atom("magical")))
# Write an Expr for each query that should be asked of the knowledge base
mythical_query = Atom("mythical")
magical_query = Atom("magical")
horned_query = Atom("horned")

# Record your answers as True or False; if you wish to use the above queries,
# they should not be run when this file is loaded
is_mythical = False # kb1.ask(mythical_query)
is_magical = True # kb1.ask(magical_query)
is_horned = True # kb1.ask(horned_query)


# Puzzle 2

# Write an Expr of the form And(...) encoding the constraints
party_constraints = And(Implies(Or(Atom("m"), Atom("a")), Atom("j")), Implies(Not(Atom("m")), Atom("a")), Implies(Atom("a"), Not(Atom("j"))))

# Compute a list of the valid attendance scenarios using a call to
# satisfying_assignments(expr)
valid_scenarios = satisfying_assignments(party_constraints)
# for v in valid_scenarios:
#    print(v)

# Write your answer to the question in the assignment
puzzle_2_question = """
Atom("a") = False
Atom("m") = True
Atom("j") = True
The only way valid way for guests to attend is if Ann does not attend, John attends, and Mary attends
"""

# Puzzle 3

# Populate the knowledge base using statements of the form kb3.tell(...)
kb3 = KnowledgeBase()
# statements of each sign

sign1 = And(Atom("p1"), Atom("e2"))
sign2 = And(Or(Atom("p1"), Atom("p2")), Or(Atom("e1"), Atom("e2")))

# If room has prize, it cannot be empty
kb3.tell(Iff(Atom("p1"), Not(Atom("e1"))))
kb3.tell(Iff(Atom("p2"), Not(Atom("e2"))))

# the consequences of each sign is true iff sign is true
kb3.tell(Iff(Atom("s1"), sign1))
kb3.tell(Iff(Atom("s2"), sign2))

# only one of the two signs can be true
kb3.tell(Iff(Atom("s1"), Not(Atom("s2"))))

 
is_p1 = kb3.ask(Atom("p1"))
is_p2 = kb3.ask(Atom("p2"))
is_s1 = kb3.ask(Atom("s1"))
is_s2 = kb3.ask(Atom("s2"))

print(is_p1)
print(is_p2)
print(is_s1)
print(is_s2)

# Write your answer to the question in the assignment; the queries you make
# should not be run when this file is loaded
puzzle_3_question = """
Atom("p1") = False
Atom("p2") = True
Atom("s1") = False
Atom("s2") = True
The prize is in room 2 and the sign on room 2 was the truth
"""

# Puzzle 4

# Populate the knowledge base using statements of the form kb4.tell(...)
kb4 = KnowledgeBase()
# statements of each suspect

adam_s = And(Atom("ia"), Atom("kb"), Not(Atom("kc")))
brown_s = And(Atom("ib"), Not(Atom("kb")))
clark_s = And(Atom("ic"), Atom("ka"), Atom("kb"), Or(Not(Atom("ia")), Not(Atom("ib"))))

# exactly one person is guilty
kb4.tell(Or(And(Atom("ia"), Atom("ib"), Not(Atom("ic"))), And(Atom("ia"), Not(Atom("ib")), Atom("ic")), And(Not(Atom("ia")), Atom("ib"), Atom("ic"))))

# the person is innocent iff they said the truth
kb4.tell(Iff(Atom("ia"), adam_s))
kb4.tell(Iff(Atom("ib"), brown_s))
kb4.tell(Iff(Atom("ic"), clark_s))

is_adam = kb4.ask(Atom("ia"))
is_brown = kb4.ask(Atom("ib"))
is_clark = kb4.ask(Atom("ic"))

print(is_adam)
print(is_brown)
print(is_clark)


# Uncomment the line corresponding to the guilty suspect
# guilty_suspect = "Adams"
guilty_suspect = "Brown"
# guilty_suspect = "Clark"

# Describe the queries you made to ascertain your findings
puzzle_4_question = """
is_adam = kb4.ask(Atom("ia")) # is adam innocent
is_brown = kb4.ask(Atom("ib")) # is brown innocent
is_clark = kb4.ask(Atom("ic")) # is clark innocent

is_brown was false while the other two were true, so Brown is guilty

"""
