import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0249
def c30620 : Cut := ⟨30620,[(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f30620 : AnnotatedLeaf := [⟨⟨50569391009482626,[0, 2, 5, 1, 11, 4, 7, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21488203028445309,[7, 9, 0, 2, 5, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30620 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c30697 : Cut := ⟨30697,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30697 : AnnotatedLeaf := [⟨⟨26985891280822143,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨45071702757105792,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t30697 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) .done .done))
def c30717 : Cut := ⟨30717,[(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f30717 : AnnotatedLeaf := [⟨⟨23699260829943166,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨48358333207984769,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30717 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c30727 : Cut := ⟨30727,[(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f30727 : AnnotatedLeaf := [⟨⟨32156971066289883,[9, 2, 10, 1, 6, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39900622971638052,[9, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t30727 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done .done))
def c30744 : Cut := ⟨30744,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f30744 : AnnotatedLeaf := [⟨⟨29533799887703240,[0, 2, 10, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42523794150224695,[0, 5, 10, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t30744 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c30800 : Cut := ⟨30800,[(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(2719696793371278,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]⟩
def f30800 : AnnotatedLeaf := [⟨⟨27469562460476610,[4, 12, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨44588031577451325,[0, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t30800 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c30948 : Cut := ⟨30948,[(9432317002704587,11790396253380733),(130873398412526144,141484755040568805),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]⟩
def f30948 : AnnotatedLeaf := [⟨⟨22115573047397281,[4, 0, 9, 8, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨49942020990530654,[0, 9, 8, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 6 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30948 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c31413 : Cut := ⟨31413,[(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]⟩
def f31413 : AnnotatedLeaf := [⟨⟨34460852091333113,[0, 9, 2, 8, 3, 11, 5, 4, 6]⟩,(.cut 2 5 true (.side 8 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨37596741946594822,[0, 7, 8, 3, 11, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31413 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c30620,c30697,c30717,c30727,c30744,c30800,c30948,c31413]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30620,t30620,c30620.box),(f30697,t30697,c30697.box),(f30717,t30717,c30717.box),(f30727,t30727,c30727.box),(f30744,t30744,c30744.box),(f30800,t30800,c30800.box),(f30948,t30948,c30948.box),(f31413,t31413,c31413.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30620 : FifthStrict.CornerKernel.rawCheck f30620 t30620 c30620.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30620 : StrictCut c30620 := physical c30620 f30620 t30620 check30620
theorem check30697 : FifthStrict.CornerKernel.rawCheck f30697 t30697 c30697.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30697 : StrictCut c30697 := physical c30697 f30697 t30697 check30697
theorem check30717 : FifthStrict.CornerKernel.rawCheck f30717 t30717 c30717.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30717 : StrictCut c30717 := physical c30717 f30717 t30717 check30717
theorem check30727 : FifthStrict.CornerKernel.rawCheck f30727 t30727 c30727.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30727 : StrictCut c30727 := physical c30727 f30727 t30727 check30727
theorem check30744 : FifthStrict.CornerKernel.rawCheck f30744 t30744 c30744.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30744 : StrictCut c30744 := physical c30744 f30744 t30744 check30744
theorem check30800 : FifthStrict.CornerKernel.rawCheck f30800 t30800 c30800.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30800 : StrictCut c30800 := physical c30800 f30800 t30800 check30800
theorem check30948 : FifthStrict.CornerKernel.rawCheck f30948 t30948 c30948.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30948 : StrictCut c30948 := physical c30948 f30948 t30948 check30948
theorem check31413 : FifthStrict.CornerKernel.rawCheck f31413 t31413 c31413.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31413 : StrictCut c31413 := physical c31413 f31413 t31413 check31413
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30620
  · exact area30697
  · exact area30717
  · exact area30727
  · exact area30744
  · exact area30800
  · exact area30948
  · exact area31413
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0249
