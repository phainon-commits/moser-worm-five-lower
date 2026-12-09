import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0809
def c6220 : Cut := ⟨6220,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(314779996674986,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16882946565018738),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6220 : AnnotatedLeaf := [⟨⟨20559646894106388,[2, 7, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨37879763063100750,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13618184080720796,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t6220 : CornerProof.Search := (.branch (1,0) (.branch (1,3) (.branch (0,0) .done (.branch (2,0) (.branch (0,1) .done .done) .done)) .done) .done)
def c6232 : Cut := ⟨6232,[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(304447658265887,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6232 : AnnotatedLeaf := [⟨⟨20559646894106388,[2, 7, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨37879763063100750,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13618184080720796,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t6232 : CornerProof.Search := (.branch (1,0) (.branch (1,3) (.branch (2,0) (.branch (1,1) .done .done) .done) (.branch (1,1) .done .done)) .done)
def c6438 : Cut := ⟨6438,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16352759758454591),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6438 : AnnotatedLeaf := [⟨⟨2062209512419829,[2, 1, 11, 7, 8, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13321681217864836,[2, 1, 11, 7, 8, 5, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨56673703307643270,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t6438 : CornerProof.Search := (.branch (1,1) (.branch (2,3) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done) .done)
def c7297 : Cut := ⟨7297,[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12376717556041798),(-16135088898960759,-13598483966856393),(13017657605218180,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f7297 : AnnotatedLeaf := [⟨⟨20421688667153103,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨41547747737959137,[5, 9, 7, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10088157632815694,[5, 9, 10, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t7297 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) (.branch (2,1) .done .done) .done))) .done)
def c7491 : Cut := ⟨7491,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8764099990887115),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7491 : AnnotatedLeaf := [⟨⟨9832155664115792,[0, 2, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15364624099522101,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46860814274290041,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t7491 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (2,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done) .done)
def c7723 : Cut := ⟨7723,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f7723 : AnnotatedLeaf := [⟨⟨61833408961391202,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5280924381819157,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨4943260694717576,[0, 6, 2, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t7723 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) .done (.branch (1,1) .done .done)))))
def c7822 : Cut := ⟨7822,[(61310060517579817,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f7822 : AnnotatedLeaf := [⟨⟨39233797312667454,[0, 9, 7, 8, 10, 1, 11, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨941240720847793,[0, 9, 8, 10, 1, 11, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨31882556004412687,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7822 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done .done)) .done)) .done)
def c7861 : Cut := ⟨7861,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7861 : AnnotatedLeaf := [⟨⟨11285560290222154,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨99565220273936,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨60672468527431844,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t7861 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)))
def cuts : List Cut := [c6220,c6232,c6438,c7297,c7491,c7723,c7822,c7861]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6220,t6220,c6220.box),(f6232,t6232,c6232.box),(f6438,t6438,c6438.box),(f7297,t7297,c7297.box),(f7491,t7491,c7491.box),(f7723,t7723,c7723.box),(f7822,t7822,c7822.box),(f7861,t7861,c7861.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6220 : FifthStrict.CornerKernel.rawCheck f6220 t6220 c6220.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6220 : StrictCut c6220 := physical c6220 f6220 t6220 check6220
theorem check6232 : FifthStrict.CornerKernel.rawCheck f6232 t6232 c6232.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6232 : StrictCut c6232 := physical c6232 f6232 t6232 check6232
theorem check6438 : FifthStrict.CornerKernel.rawCheck f6438 t6438 c6438.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6438 : StrictCut c6438 := physical c6438 f6438 t6438 check6438
theorem check7297 : FifthStrict.CornerKernel.rawCheck f7297 t7297 c7297.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7297 : StrictCut c7297 := physical c7297 f7297 t7297 check7297
theorem check7491 : FifthStrict.CornerKernel.rawCheck f7491 t7491 c7491.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7491 : StrictCut c7491 := physical c7491 f7491 t7491 check7491
theorem check7723 : FifthStrict.CornerKernel.rawCheck f7723 t7723 c7723.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7723 : StrictCut c7723 := physical c7723 f7723 t7723 check7723
theorem check7822 : FifthStrict.CornerKernel.rawCheck f7822 t7822 c7822.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7822 : StrictCut c7822 := physical c7822 f7822 t7822 check7822
theorem check7861 : FifthStrict.CornerKernel.rawCheck f7861 t7861 c7861.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7861 : StrictCut c7861 := physical c7861 f7861 t7861 check7861
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6220
  · exact area6232
  · exact area6438
  · exact area7297
  · exact area7491
  · exact area7723
  · exact area7822
  · exact area7861
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0809
