import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0895
def c26503 : Cut := ⟨26503,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26503 : AnnotatedLeaf := [⟨⟨301748093166347,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7173375870687772,[0, 7, 2, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9197302482417586,[0, 9, 7, 2, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2765774171525567,[0, 9, 7, 2, 10, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨32917241367273725,[0, 9, 7, 8, 10, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19702152052856937,[0, 9, 7, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26503 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (1,1) .done (.branch (0,0) (.branch (2,3) .done .done) .done)) .done))
def c26628 : Cut := ⟨26628,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f26628 : AnnotatedLeaf := [⟨⟨4520236717027537,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27724931114982513,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4701235233130052,[2, 7, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7990015738499933,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5395355948434247,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21725819285853652,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t26628 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done) .done))
def c26642 : Cut := ⟨26642,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]⟩
def f26642 : AnnotatedLeaf := [⟨⟨12373547093961722,[5, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1180597529440122,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28648015195630194,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16131372240317876,[0, 9, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5361872946212643,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8362189032365377,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t26642 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,3) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done))
def c26657 : Cut := ⟨26657,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]⟩
def f26657 : AnnotatedLeaf := [⟨⟨682960435139600,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6536690231631825,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18892884127566958,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16677803134421181,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17590294460514910,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11676961648653461,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26657 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done))) .done)
def c27137 : Cut := ⟨27137,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27137 : AnnotatedLeaf := [⟨⟨14701201144257163,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7487671121580913,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨889215137952409,[6, 2, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨39153322599012362,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6539586370451397,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3286597664673689,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27137 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done (.branch (1,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)))
def c27567 : Cut := ⟨27567,[(61310060517579817,63668139768255964),(84890853024341283,90196531338362613),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f27567 : AnnotatedLeaf := [⟨⟨23210890846639080,[0, 2, 10, 1, 11, 7, 12]⟩,.terminal⟩,⟨⟨10801978606099482,[0, 9, 2, 1, 3, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨1733474119445308,[0, 9, 5, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨18203553008480870,[0, 9, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9297579829498795,[0, 2, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨8810117627764398,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.rotate 7 .terminal)⟩]
def t27567 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)) .done)
def c28132 : Cut := ⟨28132,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f28132 : AnnotatedLeaf := [⟨⟨24622842684450461,[0, 9, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6826910622358082,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨18398213428240195,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9741230869942943,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9123283462275341,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3345112970660911,[2, 7, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t28132 : CornerProof.Search := (.branch (1,0) (.branch (1,3) (.branch (0,3) (.branch (1,1) (.branch (0,0) .done .done) .done) .done) .done) .done)
def c28340 : Cut := ⟨28340,[(0,4716158501352293),(240524083568966969,254672559073023850),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-2152720621883098,0)]⟩
def f28340 : AnnotatedLeaf := [⟨⟨13217593721724991,[0, 2, 12, 9, 5, 6, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨2965593909486459,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨6964494365995152,[0, 7, 12, 9, 4]⟩,.terminal⟩,⟨⟨34782297991917359,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨5424355815385187,[0, 7, 3, 1, 4, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8703258233418784,[0, 7, 3, 5, 6, 10]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t28340 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done))
def cuts : List Cut := [c26503,c26628,c26642,c26657,c27137,c27567,c28132,c28340]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26503,t26503,c26503.box),(f26628,t26628,c26628.box),(f26642,t26642,c26642.box),(f26657,t26657,c26657.box),(f27137,t27137,c27137.box),(f27567,t27567,c27567.box),(f28132,t28132,c28132.box),(f28340,t28340,c28340.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26503 : FifthStrict.CornerKernel.rawCheck f26503 t26503 c26503.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26503 : StrictCut c26503 := physical c26503 f26503 t26503 check26503
theorem check26628 : FifthStrict.CornerKernel.rawCheck f26628 t26628 c26628.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26628 : StrictCut c26628 := physical c26628 f26628 t26628 check26628
theorem check26642 : FifthStrict.CornerKernel.rawCheck f26642 t26642 c26642.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26642 : StrictCut c26642 := physical c26642 f26642 t26642 check26642
theorem check26657 : FifthStrict.CornerKernel.rawCheck f26657 t26657 c26657.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26657 : StrictCut c26657 := physical c26657 f26657 t26657 check26657
theorem check27137 : FifthStrict.CornerKernel.rawCheck f27137 t27137 c27137.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27137 : StrictCut c27137 := physical c27137 f27137 t27137 check27137
theorem check27567 : FifthStrict.CornerKernel.rawCheck f27567 t27567 c27567.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27567 : StrictCut c27567 := physical c27567 f27567 t27567 check27567
theorem check28132 : FifthStrict.CornerKernel.rawCheck f28132 t28132 c28132.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28132 : StrictCut c28132 := physical c28132 f28132 t28132 check28132
theorem check28340 : FifthStrict.CornerKernel.rawCheck f28340 t28340 c28340.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28340 : StrictCut c28340 := physical c28340 f28340 t28340 check28340
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26503
  · exact area26628
  · exact area26642
  · exact area26657
  · exact area27137
  · exact area27567
  · exact area28132
  · exact area28340
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0895
