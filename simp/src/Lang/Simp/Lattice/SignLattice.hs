module Lang.Simp.Lattice.SignLattice where 

import Lang.Simp.Lattice.CompleteLattice

data SignAbsVal = Bot   -- ^ _|_
    | Minus             -- ^ -
    | Plus              -- ^ +
    | Top               -- ^ T
    | Zero              -- ^ 0
    deriving (Show, Eq, Ord)

-- Cohort Problem 10 Exercise 2
instance CompleteLattice SignAbsVal where 
    --        T
    --      / | \
    --     -  0  +
    --      \ | /
    --       Bot
    sqSubsetEq Bot _   = True      -- bot is below everything
    sqSubsetEq _   Top = True      -- everything is below top
    sqSubsetEq a   b   = a == b    -- -, 0, + are only below themselves

    lub Bot b   = b                -- bot joined with anything is that thing
    lub a   Bot = a
    lub a   b
        | a == b    = a
        | otherwise = Top          -- two different signs (or anything with top) join to top
-- Cohort Problem 10 Exercise 2 End