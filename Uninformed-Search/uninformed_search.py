
import random
import copy
import math
from collections import deque

############################################################
# Section 1: N-Queens
############################################################

# board is list of length n such that
#   each queens position is given by row i and column board[i]

def num_placements_all(n):
    # n^2 total squares
    # there's n^2 choices for the first piece, n^2 - 1 choices for the 2nd, ..., and n^2 - n choices for the nth piece
    # so in total theres n^2 * n^2 - 1 * ... * n^2 - n ways of placement
    # since the queens are not ordered, the solution must also be divided by the ways the queens can be rearranged
    # there is n! ways for n objects to be arranged
    return math.factorial(n**2)/(math.factorial(n**2 - n) * math.factorial(n))

def num_placements_one_per_row(n):
    # each row gets 1 queen, and there's n choices for the column
    # n choices of columns for n rows, so theres n^n ways of placement
    return n**n

def n_queens_valid(board):
    for i in range(len(board)): # for each piece
        for j in range(i): # check each previous piece
            # different row is already given, so only need to check for same column or diagonal
            #   same column would just be column i == column j
            #   same diagonal would be its x-dist and y-dist are equal, so
            #       abs(column i - column j) == abs(row i - row j)
            if board[i] == board[j] or abs(board[i] - board[j]) == abs(i - j):
                return False
    
    return True


def n_queens_helper(n, board):
    # DFS for correct queen placements
    # base case: board is complete
    if len(board) == n:
        yield board
    else:
        for c in range(n): # for each possible column
            new_board = board + [c] # consider placing queen in next row at column c
            if n_queens_valid(new_board): # check if valid
                # given that new_board is valid, recursively generate further expanded boards, similar to DFS
                for soln in n_queens_helper(n, new_board):
                    yield soln


def n_queens_solutions(n):
    board = []
    result = n_queens_helper(n, board)
    for r in result:
        yield r


############################################################
# Section 2: Lights Out
############################################################

class LightsOutPuzzle(object):

    board = []
    rows = 0
    cols = 0
    def __init__(self, board):
        self.board = board
        self.rows = len(self.board)
        self.cols = len(self.board[0])

    def get_board(self):
        return self.board

    def perform_move(self, row, col):
        self.board[row][col] = not self.board[row][col]
        
        if row - 1 >= 0 :
            self.board[row-1][col] = not self.board[row-1][col]
        if row + 1 < self.rows:
            self.board[row+1][col] = not self.board[row+1][col]

        if col - 1 >= 0:
            self.board[row][col-1] = not self.board[row][col-1]
        if col + 1 < self.cols:
            self.board[row][col+1] = not self.board[row][col+1]
    
    def scramble(self):
        for r in range(self.rows):
            for c in range(self.cols):
                if random.random() < 0.5:
                    self.perform_move(r, c)

    def is_solved(self):
        for r in range(self.rows):
            for c in range(self.cols):
                if self.board[r][c] == True:
                    return False
        
        return True

    def copy(self):
        temp = copy.deepcopy(self.board)
        return LightsOutPuzzle(temp)


    def successors(self):
        # every possible successor can be found by performing move at every single grid
        for r in range(self.rows): # for every possible grid
            for c in range(self.cols):
                new_board = self.copy() # create a deep copy of board
                new_board.perform_move(r, c) # perform move on new grid
                yield (r, c), new_board
        


    def find_solution(self):
        # BFS for valid board
        q = deque()
        # convert board tuple so it can be hashed by dictionary
        start_board = tuple(tuple(row) for row in self.board)

        # visited dictionary has key value pairs of (current board) : (moves it took to get there)
        #   easy to check if board has been reached using 'in' operator
        visited = dict()
        visited[start_board] = []
        
        q.append(start_board)
        
        while q:
            curr_board = q.popleft()
            curr_moves = visited[curr_board]    
            curr_p = LightsOutPuzzle([list(row) for row in curr_board])

            # first solution is necessarily the one with the least moves in BFS
            if curr_p.is_solved():
                return curr_moves

            # if the current board is not solved
            else:
                next = curr_p.successors() # get all immediate successors
                for move, next_p in next: # for each successive board
                    next_board = tuple(tuple(row) for row in next_p.get_board())
                    if next_board not in visited: # check that board hasn't been visited
                        visited[next_board] = curr_moves + [move]
                        q.append(next_board)
        return None

def create_puzzle(rows, cols):
    board = [[False for j in range(cols)] for i in range(rows)]
    return LightsOutPuzzle(board)

############################################################
# Section 3: Linear Disk Movement
############################################################

def disk_successors_identical(grid, length):
    # successor function uses similar logic to lights out puzzle successor
    #   however, instead of perform move, there are two possible moves for each disk
    for i in range(length):
        # if there is a disk at this position
        if grid[i] == True:
            
            # Option 1: move to adjacent empty cell
            if i + 1 < length and grid[i+1] == False:
                temp_list = list(grid)
                temp_list[i] = False
                temp_list[i+1] = True
                yield (i, i+1), tuple(temp_list)
            
            # Option 2: move to empty cell two spaces away, provided disk is located between
            if i + 2 < length and grid[i+1] == True and grid[i+2] == False:
                temp_list = list(grid)
                temp_list[i] = False
                temp_list[i+2] = True
                yield (i, i+2), tuple(temp_list)


def solve_identical_disks(length, n):
    # BFS for valid disk placement
    q = deque()
    # solution will be similar to LightsOutPuzzle, using dictionary to have (grid):(moves) key value pairs
    start = tuple([True] * n + [False] * (length - n))
    end = tuple([False] * (length - n) + [True] * n)
    visited = dict()
    visited[start] = []
    q.append(start)
    
    # BFS logic will be similar to lights out puzzle
    while q:
        curr = q.popleft()
        curr_moves = visited[curr]
        if curr == end:
            return curr_moves

        else:
            next = disk_successors_identical(curr, length)
            for move, next_grid in next:
                if next_grid not in visited:
                    visited[next_grid] = curr_moves + [move]
                    q.append(next_grid)
    return []
    

def disk_successors_distinct(grid, length):
    # successor function similar to identical disks
    #   however, now there is need for additional option to move backwards since disks are now numbered

    for i in range(length):
        # if there is a disk at this position
        if grid[i] > 0:
            
            # Option 1: move to adjacent empty cell
            if i + 1 < length and grid[i+1] == 0:
                temp_list = list(grid)
                temp_list[i+1] = temp_list[i]
                temp_list[i] = 0
                
                yield (i, i+1), tuple(temp_list)
            
            # Option 2: move to empty cell two spaces away, provided disk is located between
            if i + 2 < length and grid[i+1] > 0 and grid[i+2] == 0:
                temp_list = list(grid)
                temp_list[i+2] = temp_list[i]
                temp_list[i] = 0
                
                yield (i, i+2), tuple(temp_list)

            # Option 3: move back to adjacent empty cell
            if i - 1 >= 0 and grid[i-1] == 0:
                temp_list = list(grid)
                temp_list[i-1] = temp_list[i]
                temp_list[i] = 0
                
                yield (i, i-1), tuple(temp_list)
            
            # Option 4: move to empty cell two spaces back, provided disk is located between
            if i - 2 >= 0 and grid[i-1] > 0 and grid[i-2] == 0:
                temp_list = list(grid)
                temp_list[i-2] = temp_list[i]
                temp_list[i] = 0
                
                yield (i, i-2), tuple(temp_list)


def solve_distinct_disks(length, n):
    # BFS for valid disk placement
    q = deque()
    # solution will be similar to identical disks
    #   but the start and end will be different, and so will the values representing the disks
    start = tuple(i for i in range(1,n+1)) + tuple([0] * (length - n))
    end = tuple([0] * (length - n)) + tuple(i for i in reversed(range(1,n+1)))
    visited = dict()
    visited[start] = []
    q.append(start)
    
    print(start)
    print(end)
    # BFS logic should be exact same, since the nature of the solution should not have changed
    while q:
        curr = q.popleft()
        curr_moves = visited[curr]
        if curr == end:
            return curr_moves

        else:
            next = disk_successors_distinct(curr, length)
            for move, next_grid in next:
                if next_grid not in visited:
                    visited[next_grid] = curr_moves + [move]
                    q.append(next_grid)
    return []

