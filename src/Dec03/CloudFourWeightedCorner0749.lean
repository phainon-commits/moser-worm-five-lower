import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0749
def c26079 : Cut := ⟨26079,[(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(0,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f26079 : AnnotatedLeaf := [⟨⟨11172101789356953,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6463093991788405,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14403616251247447,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14506781180689143,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25512000824845986,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26079 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))
def c26126 : Cut := ⟨26126,[(56593902016227524,61310060517579817),(7074237752028440,28296951008113761),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26126 : AnnotatedLeaf := [⟨⟨36112937878888522,[4, 9, 2, 10, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨443356685172503,[4, 0, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨576604579261123,[4, 5, 6, 10, 1]⟩,.terminal⟩,⟨⟨29626927194295452,[4, 0, 5, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5297767700310335,[2, 10, 1, 11, 8, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t26126 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (0,3) .done (.branch (0,1) .done .done)) .done) .done)
def c26259 : Cut := ⟨26259,[(56593902016227524,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2039772595028458,2719696793371278),(-9687242798473938,-8610882487532389),(0,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f26259 : AnnotatedLeaf := [⟨⟨22058044448103265,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8388612992833262,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7285473124482724,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2679120804559671,[0, 9, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31646342667949012,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t26259 : CornerProof.Search := (.branch (0,0) (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done)
def c26260 : Cut := ⟨26260,[(56593902016227524,61310060517579817),(7074237752028440,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6242030156364110,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4048044312103312)]⟩
def f26260 : AnnotatedLeaf := [⟨⟨30031597844585252,[4, 0, 2, 1, 9, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12323184972947889,[4, 0, 2, 1, 9, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6155645357059265,[4, 11, 0, 2, 12, 1, 10]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16538049536992896,[4, 11, 5, 6, 1]⟩,.terminal⟩,⟨⟨7009116326342631,[4, 11, 5, 6, 1, 7, 10]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def t26260 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done)
def c26357 : Cut := ⟨26357,[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-312828677028439),(-21757574346970227,-16318180760227671),(-12549801338072782,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f26357 : AnnotatedLeaf := [⟨⟨13412534229352341,[4, 0, 8, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨47911902401735420,[8, 1, 6, 12, 9]⟩,.terminal⟩,⟨⟨4772668952518800,[9, 8, 2, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4247664384002672,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨1712824070318700,[4, 8, 2, 5, 1, 3, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t26357 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done)
def c26362 : Cut := ⟨26362,[(0,1179039625338073),(120262041784483484,127336279536511924),(3537118876014220,10611356628042660),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f26362 : AnnotatedLeaf := [⟨⟨20185170423362710,[4, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨422676588029182,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16542695938233600,[4, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16264500951145957,[9, 5, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18642550137156485,[4, 0, 2, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t26362 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def c26400 : Cut := ⟨26400,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-13598483966856393),(5039045917723471,12896814858288754),(-10878787173485114,-9518938776799475),(0,2152720621883097)]⟩
def f26400 : AnnotatedLeaf := [⟨⟨4547118095260880,[9, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20124484042191609,[4, 12, 9, 5, 1]⟩,.terminal⟩,⟨⟨35096693884655223,[2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11628564033131262,[9, 8, 1, 4, 12]⟩,.terminal⟩,⟨⟨660733982688959,[9, 1, 4, 7]⟩,.terminal⟩]
def t26400 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done) .done)
def c26414 : Cut := ⟨26414,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26414 : AnnotatedLeaf := [⟨⟨17744041316699481,[9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14484462508341862,[9, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7793286553009066,[9, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17508359445167404,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14527444214710121,[0, 8, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩]
def t26414 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,1) (.branch (2,0) .done .done) .done)) .done)
def cuts : List Cut := [c26079,c26126,c26259,c26260,c26357,c26362,c26400,c26414]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26079,t26079,c26079.box),(f26126,t26126,c26126.box),(f26259,t26259,c26259.box),(f26260,t26260,c26260.box),(f26357,t26357,c26357.box),(f26362,t26362,c26362.box),(f26400,t26400,c26400.box),(f26414,t26414,c26414.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26079 : FifthStrict.CornerKernel.rawCheck f26079 t26079 c26079.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26079 : StrictCut c26079 := physical c26079 f26079 t26079 check26079
theorem check26126 : FifthStrict.CornerKernel.rawCheck f26126 t26126 c26126.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26126 : StrictCut c26126 := physical c26126 f26126 t26126 check26126
theorem check26259 : FifthStrict.CornerKernel.rawCheck f26259 t26259 c26259.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26259 : StrictCut c26259 := physical c26259 f26259 t26259 check26259
theorem check26260 : FifthStrict.CornerKernel.rawCheck f26260 t26260 c26260.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26260 : StrictCut c26260 := physical c26260 f26260 t26260 check26260
theorem check26357 : FifthStrict.CornerKernel.rawCheck f26357 t26357 c26357.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26357 : StrictCut c26357 := physical c26357 f26357 t26357 check26357
theorem check26362 : FifthStrict.CornerKernel.rawCheck f26362 t26362 c26362.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26362 : StrictCut c26362 := physical c26362 f26362 t26362 check26362
theorem check26400 : FifthStrict.CornerKernel.rawCheck f26400 t26400 c26400.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26400 : StrictCut c26400 := physical c26400 f26400 t26400 check26400
theorem check26414 : FifthStrict.CornerKernel.rawCheck f26414 t26414 c26414.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26414 : StrictCut c26414 := physical c26414 f26414 t26414 check26414
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26079
  · exact area26126
  · exact area26259
  · exact area26260
  · exact area26357
  · exact area26362
  · exact area26400
  · exact area26414
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0749
