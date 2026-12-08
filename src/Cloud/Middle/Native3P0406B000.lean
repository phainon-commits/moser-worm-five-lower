import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0406B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(113187804032455044,169781706048682566),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-21757574346970227),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def boxR00L : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-21757574346970227),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def boxR00LL : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-32636361520455340),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def boxR00LLL : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-32636361520455340),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def boxR00LLR : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-32636361520455340),(0,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 3, 12, 9, 10, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)
def boxR00LR : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def boxR00LRL : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def boxR00LRR : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777)]
def boxR00R : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-21757574346970227),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def boxR00RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-32636361520455340),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 2, 3, 12, 9, 6]⟩,(.cut 3 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)
def boxR00RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def boxR00RRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 3, 1, 6]⟩,.terminal⟩] .done
def boxR00RRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 12, 9, 10, 6]⟩,(.cut 1 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done))
def boxR01 : Box := [(9432317002704587,18864634005409174),(113187804032455044,169781706048682566),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,0),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def boxR01L : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,0),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def boxR01LL : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def boxR01LLL : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def boxR01LLR : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777)]
def boxR01LR : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 12, 9, 6, 4, 0]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) (.branch (2,1) .done (.branch (1,3) (.branch (0,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done)) .done) .done)
def boxR01R : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,0),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def boxR01RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 12, 9, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 12 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (2,1) (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done)) .done) .done) .done)
def boxR01RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 12, 9, 6, 10, 4, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)
def boxR02 : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR02L : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR02LL : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR02LLL : Box := [(9432317002704587,18864634005409174),(113187804032455044,120262041784483484),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR02LLR : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR02LR : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 10, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done .done)))
def boxR03 : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR03L : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR03LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR03LLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR03LLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR03LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 10, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done .done)))
def boxR04 : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR04L : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done .done)))
def boxR04R : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨2944488846723584,[0, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨35593767603253504,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨23006647506074368,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨10512690081876480,[2, 12, 1, 4, 11]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLR,boxR00LLR),(ruleR00RL,boxR00RL),(ruleR00RRL,boxR00RRL),(ruleR00RRR,boxR00RRR),(ruleR01LR,boxR01LR),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04R,boxR04R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((406,25,0,0),boxR00),((406,25,1,0),boxR01),((406,96,0,0),boxR02),((406,96,1,0),boxR03),((406,96,2,0),boxR04)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((406,25,0,0),boxR00LLL),((406,25,1,0),boxR00LRL),((406,25,2,0),boxR00LRR),((406,25,3,0),boxR01LLL),((406,25,4,0),boxR01LLR),((406,96,0,0),boxR02LLL),((406,96,1,0),boxR02LLR),((406,96,2,0),boxR03LLL),((406,96,3,0),boxR03LLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 406 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 406 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 406 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 406 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem exactR00LLL : native3View.lookup (406,25,0,0) = some boxR00LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(406,25,0,0),boxR00LLL,exactR00LLL,hit⟩
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem exactR00LRL : native3View.lookup (406,25,1,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(406,25,1,0),boxR00LRL,exactR00LRL,hit⟩
theorem exactR00LRR : native3View.lookup (406,25,2,0) = some boxR00LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(406,25,2,0),boxR00LRR,exactR00LRR,hit⟩
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)
theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (406,25,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem exactR01LLL : native3View.lookup (406,25,3,0) = some boxR01LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(406,25,3,0),boxR01LLL,exactR01LLL,hit⟩
theorem exactR01LLR : native3View.lookup (406,25,4,0) = some boxR01LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(406,25,4,0),boxR01LLR,exactR01LLR,hit⟩
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (406,25,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem exactR02LLL : native3View.lookup (406,96,0,0) = some boxR02LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(406,96,0,0),boxR02LLL,exactR02LLL,hit⟩
theorem exactR02LLR : native3View.lookup (406,96,1,0) = some boxR02LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(406,96,1,0),boxR02LLR,exactR02LLR,hit⟩
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (406,96,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem exactR03LLL : native3View.lookup (406,96,2,0) = some boxR03LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(406,96,2,0),boxR03LLL,exactR03LLL,hit⟩
theorem exactR03LLR : native3View.lookup (406,96,3,0) = some boxR03LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 8 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(406,96,3,0),boxR03LLR,exactR03LLR,hit⟩
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (406,96,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (406,96,2,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
end FifthStrict.CloudMiddle.Native3P0406B000
