import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(0,3537118876014220),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(0,3537118876014220),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 10, 1, 4, 9]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(0,3537118876014220),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR00RL : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,3537118876014220),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR00RLL : Box := [(0,2358079250676146),(311266461089251372,313035020527258482),(0,3537118876014220),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR00RLL : native3View.lookup (527,2338,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2338,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨28520679575227648,[2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨16858681735746304,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨15375678975467776,[2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨11302553751486208,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(2358079250676146,4716158501352293),(311266461089251372,314803579965265592),(0,3537118876014220),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 8, 4, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,2338,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR01LL : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨28520679575227648,[2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨16858681735746304,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨15375678975467776,[2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨11302553751486208,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(2358079250676146,4716158501352293),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR01LRL : Box := [(2358079250676146,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR01LRL : native3View.lookup (527,2338,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2338,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨28520679575227648,[2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨16858681735746304,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨15375678975467776,[2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨11302553751486208,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR01RLL : Box := [(0,2358079250676146),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR01RLL : native3View.lookup (527,2338,2,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2338,2,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨28520679575227648,[2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨16858681735746304,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨15375678975467776,[2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨11302553751486208,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(2358079250676146,4716158501352293),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR01RRL : Box := [(2358079250676146,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR01RRL : native3View.lookup (527,2338,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2338,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨28520679575227648,[2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨16858681735746304,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨15375678975467776,[2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨11302553751486208,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,2338,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR02LL : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨28520679575227648,[2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨16858681735746304,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨15375678975467776,[2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨11302553751486208,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(2358079250676146,4716158501352293),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done)))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 0 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(10763603109415485,11839963420357033),(-12238635570170754,-11898673470999344),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 4 9 true (.side 11 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,2338,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (527,2352,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2352,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (527,2352,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2352,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨1157724659693824,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨47031369849860608,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨15654546176111616,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨8213953352261888,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,2352,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (527,2352,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2352,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR04LRL : native3View.lookup (527,2352,3,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2352,3,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (527,2352,4,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2352,4,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨1157724659693824,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨47031369849860608,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨15654546176111616,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨8213953352261888,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,2352,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨1157724659693824,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨47031369849860608,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨15654546176111616,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨8213953352261888,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,2352,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR06LLL : native3View.lookup (527,2352,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2352,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LLR : native3View.lookup (527,2352,6,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2352,6,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨1157724659693824,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨47031369849860608,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨15654546176111616,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨8213953352261888,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,2352,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR07LRL : native3View.lookup (527,2354,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2354,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (527,2354,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2354,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,2354,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5, 12, 9]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 9]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,2354,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (527,2354,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2354,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (527,2354,3,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2354,3,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (527,2354,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2354,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,2354,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 5, 12, 0]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR10LLR : native3View.lookup (527,2354,5,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2354,5,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done) .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,2354,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11L : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11RL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR11RLL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 4, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR11RRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 4, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,2357,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12LRL : native3View.lookup (527,2357,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2357,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5, 9]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 4 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-13258521867684984),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,2357,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13L : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR13LL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR13RL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 5]⟩,(.cut 3 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,2358,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5, 9]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,2358,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13258521867684984,-12918559768513574),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,2358,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B026
