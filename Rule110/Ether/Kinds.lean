import Rule110.Ether.Gliders

namespace Rule110

inductive GliderKind
  | A | A2 | A3 | A4 | B | Bbar | C1 | C2 | C3 | D1 | D2 | E | E2 | E4 | E5 | Ebar | F | G
  deriving DecidableEq

structure Word where
  core : Nat
  k : Nat
  pl : Int
  pr : Int

def GliderKind.word : GliderKind → Word
  | .A => ⟨1, 1, 1, 9⟩
  | .A2 => ⟨1, 1, 1, 3⟩
  | .A3 => ⟨1, 1, 1, 11⟩
  | .A4 => ⟨3, 3, 4, 8⟩
  | .B => ⟨1, 1, 1, 7⟩
  | .Bbar => ⟨610, 10, 3, 9⟩
  | .C1 => ⟨7, 3, 1, 6⟩
  | .C2 => ⟨0, 1, 6, 3⟩
  | .C3 => ⟨3, 2, 4, 7⟩
  | .D1 => ⟨59, 7, 4, 7⟩
  | .D2 => ⟨0, 3, 9, 4⟩
  | .E => ⟨3, 4, 1, 10⟩
  | .E2 => ⟨111, 7, 1, 2⟩
  | .E4 => ⟨1823, 13, 0, 13⟩
  | .E5 => ⟨1016800, 21, 9, 0⟩
  | .Ebar => ⟨56, 7, 12, 5⟩
  | .F => ⟨13051, 14, 4, 3⟩
  | .G => ⟨59, 6, 5, 9⟩

def GliderKind.config (g : GliderKind) : Config := glider g.word.core g.word.k g.word.pl g.word.pr

theorem GliderKind.config_good (g : GliderKind) : g.config.Good := glider_good _ _ _ _

structure Returns (g : GliderKind) where
  T : Nat
  d : Int
  pos : 0 < T
  sound : ∀ i, evolve T g.config.row i = g.config.row (i - d)

def Returns.mk' (g : GliderKind) (T : Nat) (d : Int) (hT : 0 < T) (h : g.config.returns T d = true) : Returns g :=
  ⟨T, d, hT, Config.returns_sound (g.config_good) h⟩

def GliderKind.returns : (g : GliderKind) → Returns g
  | .A => .mk' .A 3 2 (by decide) (by decide +kernel)
  | .A2 => .mk' .A2 3 2 (by decide) (by decide +kernel)
  | .A3 => .mk' .A3 3 2 (by decide) (by decide +kernel)
  | .A4 => .mk' .A4 3 2 (by decide) (by decide +kernel)
  | .B => .mk' .B 4 (-2) (by decide) (by decide +kernel)
  | .Bbar => .mk' .Bbar 12 (-6) (by decide) (by decide +kernel)
  | .C1 => .mk' .C1 7 0 (by decide) (by decide +kernel)
  | .C2 => .mk' .C2 7 0 (by decide) (by decide +kernel)
  | .C3 => .mk' .C3 7 0 (by decide) (by decide +kernel)
  | .D1 => .mk' .D1 10 2 (by decide) (by decide +kernel)
  | .D2 => .mk' .D2 10 2 (by decide) (by decide +kernel)
  | .E => .mk' .E 15 (-4) (by decide) (by decide +kernel)
  | .E2 => .mk' .E2 15 (-4) (by decide) (by decide +kernel)
  | .E4 => .mk' .E4 15 (-4) (by decide) (by decide +kernel)
  | .E5 => .mk' .E5 15 (-4) (by decide) (by decide +kernel)
  | .Ebar => .mk' .Ebar 30 (-8) (by decide) (by decide +kernel)
  | .F => .mk' .F 36 (-4) (by decide) (by decide +kernel)
  | .G => .mk' .G 42 (-14) (by decide) (by decide +kernel)

end Rule110
