import OMAReductions.R_wp_osserman_conjecture_R1_H2_R1_H1_R1

-- Credit: @ihor-sokoliuk
/- The certificate uses permutations of the five slots as formal symbols.
   It stays valid after identifying any of the indices. Pair exchange
   transports first-pair skew to the last pair. -/

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro I T left pair second symm l i j k b
  have right (l i j k b : I) : T l i j k b + T l i j b k = 0 := by
    rw [pair l i j k b, pair l i j b k]
    exact left l k b i j
  have h : (12 : ℝ) * T l i j k b = 0 := by
    linear_combination
        left b j i l k
        + 3 * left i b l j k
        + 2 * left i b l k j
        + 4 * left i j l k b
        + left j b l k i
        + left j i b l k
        + left j k b i l
        + left j l k b i
        + left l i b j k
        + left l i k b j
        + 2 * pair b i l j k
        + pair b j l k i
        + 2 * pair i j k b l
        + pair i l k b j
        + 3 * pair j i l k b
        + pair j l b i k
        + 2 * pair j l k i b
        + 3 * pair k i j b l
        + 2 * pair k i l b j
        + pair l j k b i
        + 2 * right b k i j l
        + 2 * right i b k j l
        + right j b l i k
        + right k b l i j
        + 2 * right l b i j k
        + 11 * right l i j k b
        + 4 * right l k b i j
        + 2 * second b j k i l
        + second b j l i k
        + 2 * second i b j l k
        + 2 * second k b i l j
        + 4 * second l k b i j
        + second l k i j b
        + symm k i j l b
        + symm k l b j i
        - left b i k j l
        - 2 * left b i k l j
        - left b l j k i
        - 2 * left i b k j l
        - left k b l j i
        - 8 * left l k b i j
        - 3 * pair b j i l k
        - pair b j l i k
        - 4 * pair i j l k b
        - pair j b k i l
        - 2 * pair j b l k i
        - 10 * pair l i j b k
        - 4 * pair l k b j i
        - 4 * right b l k j i
        - 2 * right i k b l j
        - 2 * right i l b k j
        - right i l k j b
        - 2 * right j l b k i
        - 2 * right j l k b i
        - right k i j l b
        - 2 * right k i l j b
        - right l i k b j
        - right l k i j b
        - 2 * second i j k b l
        - second i l b j k
        - 4 * second j i l k b
        - second j k l b i
        - symm i b j l k
        - 2 * symm i b l k j
        - symm l i j b k
  linarith only [h]
