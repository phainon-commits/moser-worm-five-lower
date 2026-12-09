import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0242
def c19335 : Cut := ⟨19335,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f19335 : AnnotatedLeaf := [⟨⟨5006532666602429,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨67051061371325506,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19335 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done .done) .done)
def c19942 : Cut := ⟨19942,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19942 : AnnotatedLeaf := [⟨⟨52371009419148851,[0, 5, 6, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19686584618779084,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩]
def t19942 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c19964 : Cut := ⟨19964,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19964 : AnnotatedLeaf := [⟨⟨22613443464187298,[0, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨49444150573740637,[0, 9, 5, 1, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t19964 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
def c19997 : Cut := ⟨19997,[(58951981266903670,61310060517579817),(91965090776369723,99039328528398163),(0,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-11219454581394166,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19997 : AnnotatedLeaf := [⟨⟨13936349415221279,[0, 8, 5, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨58121244622706656,[0, 9, 8, 2, 10, 3, 4, 7, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t19997 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c20011 : Cut := ⟨20011,[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f20011 : AnnotatedLeaf := [⟨⟨41929797317721014,[2, 10, 1, 3, 7, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨30127796720206921,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t20011 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c20149 : Cut := ⟨20149,[(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]⟩
def f20149 : AnnotatedLeaf := [⟨⟨24990788503388887,[4, 7, 12, 9, 2, 1, 11, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨47066805534539048,[9, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩]
def t20149 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done .done) .done)
def c20297 : Cut := ⟨20297,[(0,4716158501352293),(127336279536511924,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11294675503810359),(5439393586742556,10878787173485113),(8610882487532388,16584011312696752),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]⟩
def f20297 : AnnotatedLeaf := [⟨⟨59611129270485848,[0, 8, 10, 11, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12446464767442087,[0, 2, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩]
def t20297 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c20319 : Cut := ⟨20319,[(9432317002704587,14148475504056880),(141484755040568805,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f20319 : AnnotatedLeaf := [⟨⟨56014933486897221,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16042660551030714,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20319 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c19335,c19942,c19964,c19997,c20011,c20149,c20297,c20319]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19335,t19335,c19335.box),(f19942,t19942,c19942.box),(f19964,t19964,c19964.box),(f19997,t19997,c19997.box),(f20011,t20011,c20011.box),(f20149,t20149,c20149.box),(f20297,t20297,c20297.box),(f20319,t20319,c20319.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19335 : FifthStrict.CornerKernel.rawCheck f19335 t19335 c19335.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19335 : StrictCut c19335 := physical c19335 f19335 t19335 check19335
theorem check19942 : FifthStrict.CornerKernel.rawCheck f19942 t19942 c19942.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19942 : StrictCut c19942 := physical c19942 f19942 t19942 check19942
theorem check19964 : FifthStrict.CornerKernel.rawCheck f19964 t19964 c19964.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19964 : StrictCut c19964 := physical c19964 f19964 t19964 check19964
theorem check19997 : FifthStrict.CornerKernel.rawCheck f19997 t19997 c19997.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19997 : StrictCut c19997 := physical c19997 f19997 t19997 check19997
theorem check20011 : FifthStrict.CornerKernel.rawCheck f20011 t20011 c20011.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20011 : StrictCut c20011 := physical c20011 f20011 t20011 check20011
theorem check20149 : FifthStrict.CornerKernel.rawCheck f20149 t20149 c20149.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20149 : StrictCut c20149 := physical c20149 f20149 t20149 check20149
theorem check20297 : FifthStrict.CornerKernel.rawCheck f20297 t20297 c20297.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20297 : StrictCut c20297 := physical c20297 f20297 t20297 check20297
theorem check20319 : FifthStrict.CornerKernel.rawCheck f20319 t20319 c20319.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20319 : StrictCut c20319 := physical c20319 f20319 t20319 check20319
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19335
  · exact area19942
  · exact area19964
  · exact area19997
  · exact area20011
  · exact area20149
  · exact area20297
  · exact area20319
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0242
