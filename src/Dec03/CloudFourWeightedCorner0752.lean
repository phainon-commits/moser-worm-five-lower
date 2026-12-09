import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0752
def c27236 : Cut := ⟨27236,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f27236 : AnnotatedLeaf := [⟨⟨847410132985181,[9, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26180032682063217,[9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨11575259860233,[9, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20095076401286601,[4, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨24923499561732701,[4, 9, 2, 1, 3]⟩,.terminal⟩]
def t27236 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)
def c27435 : Cut := ⟨27435,[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27435 : AnnotatedLeaf := [⟨⟨18076009986169827,[0, 9, 6, 2, 7, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4124266474788661,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12730613225006738,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11778061263334841,[0, 9, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25348643088627866,[0, 6, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t27435 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done)
def c27787 : Cut := ⟨27787,[(16506554754733027,18864634005409174),(120262041784483484,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-10878787173485114),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f27787 : AnnotatedLeaf := [⟨⟨5810909138889622,[9, 8, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5744449194929342,[9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11089863321972594,[9, 8, 5, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11174554485742816,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 4 6 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38237817896393561,[9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t27787 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (1,0) (.branch (2,0) .done .done) .done) .done))
def c27847 : Cut := ⟨27847,[(56593902016227524,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-7479735346691923,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f27847 : AnnotatedLeaf := [⟨⟨2033660866026884,[0, 2, 10, 3, 6]⟩,.terminal⟩,⟨⟨57386141309580031,[0, 9, 8, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨66340256230242,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1032246362608906,[8, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨11539205243481870,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t27847 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (1,0) .done (.branch (1,1) .done .done))))
def c28093 : Cut := ⟨28093,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-2152720621883098,0),(-8159090380113836,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f28093 : AnnotatedLeaf := [⟨⟨27305251807329681,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨940510704422084,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨27580191736446909,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2718203252901450,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13513436536827809,[0, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t28093 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done)
def c28137 : Cut := ⟨28137,[(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,339962099171409),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f28137 : AnnotatedLeaf := [⟨⟨15602562830266327,[2, 7, 1, 3, 5, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨3892630425117345,[2, 10, 1, 3, 5, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨19620432164192997,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18713508727483655,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14228459890867610,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28137 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done))
def c28288 : Cut := ⟨28288,[(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(3537118876014220,10611356628042660),(10878787173485113,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]⟩
def f28288 : AnnotatedLeaf := [⟨⟨15136893366519121,[0, 9, 2, 10, 1, 11, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13544540584640228,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23530319950754119,[0, 2, 3, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7497788952030350,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12348051183984116,[7, 10, 1, 11, 5, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t28288 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (0,1) .done (.branch (2,3) .done .done)) .done) .done)
def c28504 : Cut := ⟨28504,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-14278408165199213),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28504 : AnnotatedLeaf := [⟨⟨27161314772931538,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19974444402724659,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6324954395870926,[6, 2, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨2896416673655009,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨15700463792745800,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28504 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (0,3) .done .done) .done) .done))
def cuts : List Cut := [c27236,c27435,c27787,c27847,c28093,c28137,c28288,c28504]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27236,t27236,c27236.box),(f27435,t27435,c27435.box),(f27787,t27787,c27787.box),(f27847,t27847,c27847.box),(f28093,t28093,c28093.box),(f28137,t28137,c28137.box),(f28288,t28288,c28288.box),(f28504,t28504,c28504.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27236 : FifthStrict.CornerKernel.rawCheck f27236 t27236 c27236.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27236 : StrictCut c27236 := physical c27236 f27236 t27236 check27236
theorem check27435 : FifthStrict.CornerKernel.rawCheck f27435 t27435 c27435.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27435 : StrictCut c27435 := physical c27435 f27435 t27435 check27435
theorem check27787 : FifthStrict.CornerKernel.rawCheck f27787 t27787 c27787.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27787 : StrictCut c27787 := physical c27787 f27787 t27787 check27787
theorem check27847 : FifthStrict.CornerKernel.rawCheck f27847 t27847 c27847.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27847 : StrictCut c27847 := physical c27847 f27847 t27847 check27847
theorem check28093 : FifthStrict.CornerKernel.rawCheck f28093 t28093 c28093.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28093 : StrictCut c28093 := physical c28093 f28093 t28093 check28093
theorem check28137 : FifthStrict.CornerKernel.rawCheck f28137 t28137 c28137.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28137 : StrictCut c28137 := physical c28137 f28137 t28137 check28137
theorem check28288 : FifthStrict.CornerKernel.rawCheck f28288 t28288 c28288.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28288 : StrictCut c28288 := physical c28288 f28288 t28288 check28288
theorem check28504 : FifthStrict.CornerKernel.rawCheck f28504 t28504 c28504.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28504 : StrictCut c28504 := physical c28504 f28504 t28504 check28504
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27236
  · exact area27435
  · exact area27787
  · exact area27847
  · exact area28093
  · exact area28137
  · exact area28288
  · exact area28504
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0752
