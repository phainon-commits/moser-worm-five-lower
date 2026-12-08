import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0256B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585628057901208,0),(-21757574346970227,0),(-17221764975064777,0)]
def boxR00L : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-10585628057901208,0),(-21757574346970227,0),(-17221764975064777,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨44853819770395904,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨5604630074170880,[2, 3, 1, 4]⟩,.terminal⟩,⟨⟨21599144193361152,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR00R : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585628057901208,0),(-21757574346970227,0),(-17221764975064777,0)]
def boxR00RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585628057901208,0),(-21757574346970227,0),(-17221764975064777,0)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR00RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585628057901208,0),(-21757574346970227,0),(-17221764975064777,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨46819571227718400,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨5988833046454784,[2, 3, 1, 4]⟩,.terminal⟩,⟨⟨19249189763754752,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR01 : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585546632819945,0),(-21757574346970227,0),(-15056441479984447,0)]
def boxR01L : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-10585546632819945,0),(-21757574346970227,0),(-15056441479984447,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨44853819770395904,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨5604630074170880,[2, 3, 1, 4]⟩,.terminal⟩,⟨⟨21599144193361152,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR01R : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585546632819945,0),(-21757574346970227,0),(-15056441479984447,0)]
def boxR01RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585546632819945,0),(-21757574346970227,0),(-15056441479984447,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR01RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585546632819945,0),(-21757574346970227,0),(-15056441479984447,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨46819571227718400,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨5988833046454784,[2, 3, 1, 4]⟩,.terminal⟩,⟨⟨19249189763754752,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR02 : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8108091978221462,0),(-21757574346970227,0),(-17221764975064777,0)]
def boxR02L : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8108091978221462,0),(-21757574346970227,0),(-17221764975064777,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨44853819770395904,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨5604630074170880,[2, 3, 1, 4]⟩,.terminal⟩,⟨⟨21599144193361152,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR02R : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8108091978221462,0),(-21757574346970227,0),(-17221764975064777,0)]
def boxR02RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8108091978221462,0),(-21757574346970227,0),(-17221764975064777,0)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR02RR : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8108091978221462,0),(-21757574346970227,0),(-17221764975064777,0)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨46819571227718400,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨5988833046454784,[2, 3, 1, 4]⟩,.terminal⟩,⟨⟨19249189763754752,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(73100456770960552,75458536021636699),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11154246782245484,-10763603109415486),(-19037877553598949,-16318180760227671),(-15476176965255377,-13450903889371221),(-8839014578456656,-8159090380113836),(-4305441243766195,-2160494915703849)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 5, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-10675455054628889,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12469173934375923,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9464139516965586,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9094092786815388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 6]⟩,.terminal⟩] .done
def boxR07 : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10149886419266633,-9226518071410471),(-20397725950284588,-19037877553598949),(-13123345919545490,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨53757944531363840,[4, 8, 1, 6]⟩,.terminal⟩,⟨⟨18299649506564096,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08 : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def boxR08L : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(0,1768559438007110),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 12]⟩,.terminal⟩] .done
def boxR08R : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(1768559438007110,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 5, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-14904644952384148,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-465087093806521)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨66881024370599424,[9, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨5176569667328512,[4, 2, 8, 5, 1]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))
def boxR10 : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-14065083189273799,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-1017043220105466)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨58610606097387776,[9, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨5176389135273728,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨1475679770221824,[4, 2, 8, 1, 12]⟩,.terminal⟩,⟨⟨6794919035044608,[4, 2, 8, 10, 1]⟩,.terminal⟩] .done
def boxR11 : Box := [(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(-22437498545313047,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-9436981009772690),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR12 : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10050686891282437),(-13598483966856393,-10878787173485114),(-15823236602331534,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def boxR12L : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10050686891282437),(-13598483966856393,-10878787173485114),(-15823236602331534,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]
def ruleR12L : FullHigh.Rule := .corner [⟨⟨45565081132327424,[4, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨26492512905600512,[4, 9, 2, 1, 11]⟩,.terminal⟩] .done
def boxR12R : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10050686891282437),(-13598483966856393,-10878787173485114),(-15823236602331534,-12916323731298583),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]
def ruleR12R : FullHigh.Rule := .corner [⟨⟨39483593643017472,[5, 1, 11, 4, 9, 2]⟩,.terminal⟩,⟨⟨32574000394910464,[4, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR13 : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10750450436775743,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-9768241298780090),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨45565081132327424,[4, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨26492512905600512,[4, 9, 2, 1, 11]⟩,.terminal⟩] .done
def boxR14 : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12672615580775086,-8610882487532389),(-19037877553598949,-16318180760227671),(-14939815543458120,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)
def boxR15 : Box := [(63668139768255964,66026219018932111),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12051795453005974,-8610882487532389),(-19037877553598949,-16318180760227671),(-14875527199209361,-12916323731298583),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08L,boxR08L),(ruleR08R,boxR08R),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12L,boxR12L),(ruleR12R,boxR12R),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((256,14,2,0),boxR00),((256,14,4,0),boxR01),((256,14,6,0),boxR02),((256,654,0,0),boxR03),((256,790,2,0),boxR04),((256,2008,0,0),boxR05),((256,4671,3,0),boxR06),((256,4677,1,0),boxR07),((256,4684,1,0),boxR08),((256,4684,3,0),boxR09),((256,4684,6,0),boxR10),((256,5026,0,0),boxR11),((256,5465,4,0),boxR12),((256,5465,8,0),boxR13),((256,5465,11,0),boxR14),((256,5473,0,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 256 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 256 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (256,14,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (256,14,4,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (256,14,6,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (256,654,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (256,790,2,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (256,2008,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (256,4671,3,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (256,4677,1,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (256,4684,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (256,4684,3,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (256,4684,6,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (256,5026,0,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit
theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (256,5465,4,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (256,5465,8,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (256,5465,11,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (256,5473,0,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0256B000
