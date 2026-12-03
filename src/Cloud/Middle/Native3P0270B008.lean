import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR00LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR00LLR : native3View.lookup (270,1984,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1984,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,1984,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR01LLL : native3View.lookup (270,1984,1,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1984,1,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR01LLR : native3View.lookup (270,1984,2,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1984,2,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 3, 1, 6, 4, 12, 9]⟩,(.rotate 4 .terminal)⟩] (.branch (2,0) .done (.branch (1,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done))

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR01RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR01RLL : native3View.lookup (270,1984,3,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1984,3,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR01RLR : native3View.lookup (270,1984,4,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1984,4,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR01RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR01RRL : native3View.lookup (270,1984,5,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1984,5,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,1984,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 6, 7, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 6, 7, 4, 12, 9]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 7]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,1984,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR03L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR03LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR03LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

theorem exactR03LRL : native3View.lookup (270,2014,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2014,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

theorem exactR03LRR : native3View.lookup (270,2014,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2014,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR03RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 12, 9]⟩,(.rotate 6 .terminal)⟩] (.branch (1,0) (.branch (1,3) .done (.branch (2,1) (.branch (1,1) .done .done) .done)) .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,2014,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR04L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR04LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR04LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

theorem exactR04LRL : native3View.lookup (270,2014,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2014,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 6, 4, 12, 9]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,2014,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 3, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7, 9]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 3, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,2053,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def boxR06L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def boxR06LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def boxR06LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

theorem exactR06LRL : native3View.lookup (270,2122,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2122,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

theorem exactR06LRR : native3View.lookup (270,2122,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2122,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,2122,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def boxR07L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def boxR07LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def boxR07LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

theorem exactR07LRL : native3View.lookup (270,2122,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2122,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,2122,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def boxR08L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,2122,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def boxR09L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨42381487707294720,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15431557246015232,[7, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1878959875968768,[5, 1, 11, 6, 4, 7, 2, 8]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4889458415539968,[8, 1, 11, 6, 4, 12, 2]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨7476130793109248,[11, 4, 12, 9, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,5381801554707742)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,2167,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR10LLR : native3View.lookup (270,2192,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2192,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR10RLR : native3View.lookup (270,2192,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2192,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,2192,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR11LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR11LLR : native3View.lookup (270,2192,2,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2192,2,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,1) .done (.branch (1,0) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR11RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR11RLR : native3View.lookup (270,2192,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2192,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR11RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR11RRR : native3View.lookup (270,2192,4,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2192,4,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,2192,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR12LLL : native3View.lookup (270,2192,5,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2192,5,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 7, 9]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR12LRL : native3View.lookup (270,2192,6,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2192,6,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 7, 4, 12, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR12RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR12RLL : native3View.lookup (270,2192,7,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2192,7,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 7]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR12RRL : native3View.lookup (270,2192,8,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2192,8,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 7, 4]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,2192,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR13LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR13LRL : native3View.lookup (270,2192,9,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2192,9,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR13RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR13RRL : native3View.lookup (270,2192,10,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2192,10,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,2192,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR14RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR14RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR14RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,2250,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR15RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR15RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 12, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)) .done))

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,2291,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B008
