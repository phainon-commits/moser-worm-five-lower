import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0266B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR00L : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def boxR00LL : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def boxR00LLL : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(0,4305441243766194)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def boxR00LLR : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def boxR00LR : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 5, 1, 11, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))
def boxR00R : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def boxR00RL : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def boxR00RLL : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR00RLR : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def boxR00RR : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 5, 1, 11]⟩,(.rotate 5 .terminal)⟩] .done
def boxR01 : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]
def boxR01L : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def boxR01LL : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def boxR01LLL : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR01LLR : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]
def boxR01LR : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def boxR01LRL : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR01LRR : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]
def boxR01R : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def boxR01RL : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def boxR01RLL : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def boxR01RLR : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR01RR : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 1, 11]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02LL : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02LLL : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def boxR02LLR : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 3, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR02LR : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 3, 6, 4]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (2,0) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done)
def boxR02R : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨42123111698130432,[8, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29934482339797504,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LL : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LLL : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR03LLR : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)
def boxR03LR : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨42123111698130432,[8, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29934482339797504,[0, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LR,boxR00LR),(ruleR00RLL,boxR00RLL),(ruleR00RR,boxR00RR),(ruleR01RR,boxR01RR),(ruleR02LLR,boxR02LLR),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03LLR,boxR03LLR),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((266,683,0,0),boxR00),((266,683,1,0),boxR01),((266,804,0,0),boxR02),((266,804,1,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((266,683,0,0),boxR00LLR),((266,683,1,0),boxR00RLR),((266,683,2,0),boxR01LLL),((266,683,3,0),boxR01LLR),((266,683,4,0),boxR01LRL),((266,683,5,0),boxR01LRR),((266,683,6,0),boxR01RLL),((266,683,7,0),boxR01RLR),((266,804,0,0),boxR02LLL),((266,804,1,0),boxR03LLL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 266 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 266 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 266 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 266 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem exactR00LLR : native3View.lookup (266,683,0,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(266,683,0,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)
theorem exactR00RLR : native3View.lookup (266,683,1,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(266,683,1,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (266,683,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem exactR01LLL : native3View.lookup (266,683,2,0) = some boxR01LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(266,683,2,0),boxR01LLL,exactR01LLL,hit⟩
theorem exactR01LLR : native3View.lookup (266,683,3,0) = some boxR01LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(266,683,3,0),boxR01LLR,exactR01LLR,hit⟩
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem exactR01LRL : native3View.lookup (266,683,4,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(266,683,4,0),boxR01LRL,exactR01LRL,hit⟩
theorem exactR01LRR : native3View.lookup (266,683,5,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(266,683,5,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem exactR01RLL : native3View.lookup (266,683,6,0) = some boxR01RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(266,683,6,0),boxR01RLL,exactR01RLL,hit⟩
theorem exactR01RLR : native3View.lookup (266,683,7,0) = some boxR01RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(266,683,7,0),boxR01RLR,exactR01RLR,hit⟩
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (266,683,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem exactR02LLL : native3View.lookup (266,804,0,0) = some boxR02LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 8 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(266,804,0,0),boxR02LLL,exactR02LLL,hit⟩
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (266,804,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem exactR03LLL : native3View.lookup (266,804,1,0) = some boxR03LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 9 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(266,804,1,0),boxR03LLL,exactR03LLL,hit⟩
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (266,804,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0266B000
