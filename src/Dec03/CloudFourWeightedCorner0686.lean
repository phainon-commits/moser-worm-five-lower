import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0686
def c29032 : Cut := ⟨29032,[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-10225422953944712),(1359848396685639,4079545190056917),(-4305441243766195,0)]⟩
def f29032 : AnnotatedLeaf := [⟨⟨23506477726681312,[0, 8, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23957027633236245,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24594088678010378,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t29032 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done))
def c29059 : Cut := ⟨29059,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f29059 : AnnotatedLeaf := [⟨⟨38182891202704616,[0, 2, 12, 3, 7, 10]⟩,(.cut 2 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1558667584456065,[11, 5, 3, 4]⟩,.terminal⟩,⟨⟨32316035250767254,[11, 2, 12, 3, 7]⟩,.terminal⟩]
def t29059 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,3) .done .done))) .done)
def c29118 : Cut := ⟨29118,[(4716158501352293,9432317002704587),(113187804032455044,134410517288540364),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,12916323731298582),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)]⟩
def f29118 : AnnotatedLeaf := [⟨⟨61659875828203798,[4, 12, 2, 1]⟩,.terminal⟩,⟨⟨2209291453695205,[9, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨8188426756028932,[4, 12, 2, 1, 11]⟩,.terminal⟩]
def t29118 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)
def c29172 : Cut := ⟨29172,[(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29172 : AnnotatedLeaf := [⟨⟨6384068140176633,[4, 7, 12, 9, 10, 1, 6]⟩,.terminal⟩,⟨⟨41981557080151992,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23691968817599310,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t29172 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,1) .done .done) .done)) .done)
def c29186 : Cut := ⟨29186,[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,0),(4305441243766194,6458161865649291)]⟩
def f29186 : AnnotatedLeaf := [⟨⟨26640242675552437,[0, 8, 3, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4272771771781278,[0, 8, 3, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨41144579590594220,[2, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t29186 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (2,0) .done .done) .done) .done))
def c29187 : Cut := ⟨29187,[(0,9432317002704587),(123799160660497704,125567720098504814),(0,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10711384412168080),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,0),(0,6458161865649291)]⟩
def f29187 : AnnotatedLeaf := [⟨⟨43126912393269668,[7, 0, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3130251492643430,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25800430152014837,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩]
def t29187 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)
def c29204 : Cut := ⟨29204,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]⟩
def f29204 : AnnotatedLeaf := [⟨⟨10958232112063809,[2, 1, 11, 4, 12, 9, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25170137260875904,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35929224664988221,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t29204 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done)
def c29225 : Cut := ⟨29225,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29225 : AnnotatedLeaf := [⟨⟨43323865541556091,[0, 2, 5, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨21661932806806843,[4, 0, 5, 1, 6]⟩,.terminal⟩,⟨⟨7071795689565001,[0, 5, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩]
def t29225 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))
def cuts : List Cut := [c29032,c29059,c29118,c29172,c29186,c29187,c29204,c29225]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29032,t29032,c29032.box),(f29059,t29059,c29059.box),(f29118,t29118,c29118.box),(f29172,t29172,c29172.box),(f29186,t29186,c29186.box),(f29187,t29187,c29187.box),(f29204,t29204,c29204.box),(f29225,t29225,c29225.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29032 : FifthStrict.CornerKernel.rawCheck f29032 t29032 c29032.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29032 : StrictCut c29032 := physical c29032 f29032 t29032 check29032
theorem check29059 : FifthStrict.CornerKernel.rawCheck f29059 t29059 c29059.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29059 : StrictCut c29059 := physical c29059 f29059 t29059 check29059
theorem check29118 : FifthStrict.CornerKernel.rawCheck f29118 t29118 c29118.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29118 : StrictCut c29118 := physical c29118 f29118 t29118 check29118
theorem check29172 : FifthStrict.CornerKernel.rawCheck f29172 t29172 c29172.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29172 : StrictCut c29172 := physical c29172 f29172 t29172 check29172
theorem check29186 : FifthStrict.CornerKernel.rawCheck f29186 t29186 c29186.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29186 : StrictCut c29186 := physical c29186 f29186 t29186 check29186
theorem check29187 : FifthStrict.CornerKernel.rawCheck f29187 t29187 c29187.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29187 : StrictCut c29187 := physical c29187 f29187 t29187 check29187
theorem check29204 : FifthStrict.CornerKernel.rawCheck f29204 t29204 c29204.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29204 : StrictCut c29204 := physical c29204 f29204 t29204 check29204
theorem check29225 : FifthStrict.CornerKernel.rawCheck f29225 t29225 c29225.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29225 : StrictCut c29225 := physical c29225 f29225 t29225 check29225
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29032
  · exact area29059
  · exact area29118
  · exact area29172
  · exact area29186
  · exact area29187
  · exact area29204
  · exact area29225
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0686
