import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0128
def c320 : Cut := ⟨320,[(56593902016227524,61310060517579817),(106113566280426603,113187804032455044),(0,14148475504056880),(-19037877553598949,-17678029156913310),(2152720621883097,2690900777353871),(-21757574346970227,-16318180760227671),(0,3349582847334273),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f320 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 8, 2, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t320 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (1,3) (.branch (2,3) .done .done) .done)) .done)
def c324 : Cut := ⟨324,[(0,9432317002704587),(82238013867330617,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(10763603109415485,11301783264886259),(0,5439393586742556),(0,4305441243766194)]⟩
def f324 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t324 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done)
def c328 : Cut := ⟨328,[(56593902016227524,66026219018932111),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,14278408165199210),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f328 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 3, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t328 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done))
def c329 : Cut := ⟨329,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-6458161865649292,-6189071787913905),(0,2719696793371278),(-2152720621883098,0)]⟩
def f329 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t329 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done)
def c334 : Cut := ⟨334,[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,16318180760227669),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-12696161840778860,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f334 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t334 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))
def c352 : Cut := ⟨352,[(60425780798576261,60720540704910780),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5609374636328260),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f352 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 3, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t352 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done (.branch (0,0) .done .done))) .done)
def c395 : Cut := ⟨395,[(64847179393594037,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4509010432106804),(2719696793371278,5439393586742556),(-10826770958076955,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]⟩
def f395 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t395 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))
def c402 : Cut := ⟨402,[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f402 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t402 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (0,0) .done (.branch (1,0) .done .done))) .done)
def cuts : List Cut := [c320,c324,c328,c329,c334,c352,c395,c402]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f320,t320,c320.box),(f324,t324,c324.box),(f328,t328,c328.box),(f329,t329,c329.box),(f334,t334,c334.box),(f352,t352,c352.box),(f395,t395,c395.box),(f402,t402,c402.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check320 : FifthStrict.CornerKernel.rawCheck f320 t320 c320.box = true := check_of_batch batchCheckOK 0 rfl
theorem area320 : StrictCut c320 := physical c320 f320 t320 check320
theorem check324 : FifthStrict.CornerKernel.rawCheck f324 t324 c324.box = true := check_of_batch batchCheckOK 1 rfl
theorem area324 : StrictCut c324 := physical c324 f324 t324 check324
theorem check328 : FifthStrict.CornerKernel.rawCheck f328 t328 c328.box = true := check_of_batch batchCheckOK 2 rfl
theorem area328 : StrictCut c328 := physical c328 f328 t328 check328
theorem check329 : FifthStrict.CornerKernel.rawCheck f329 t329 c329.box = true := check_of_batch batchCheckOK 3 rfl
theorem area329 : StrictCut c329 := physical c329 f329 t329 check329
theorem check334 : FifthStrict.CornerKernel.rawCheck f334 t334 c334.box = true := check_of_batch batchCheckOK 4 rfl
theorem area334 : StrictCut c334 := physical c334 f334 t334 check334
theorem check352 : FifthStrict.CornerKernel.rawCheck f352 t352 c352.box = true := check_of_batch batchCheckOK 5 rfl
theorem area352 : StrictCut c352 := physical c352 f352 t352 check352
theorem check395 : FifthStrict.CornerKernel.rawCheck f395 t395 c395.box = true := check_of_batch batchCheckOK 6 rfl
theorem area395 : StrictCut c395 := physical c395 f395 t395 check395
theorem check402 : FifthStrict.CornerKernel.rawCheck f402 t402 c402.box = true := check_of_batch batchCheckOK 7 rfl
theorem area402 : StrictCut c402 := physical c402 f402 t402 check402
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area320
  · exact area324
  · exact area328
  · exact area329
  · exact area334
  · exact area352
  · exact area395
  · exact area402
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0128
