import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0325
def c13316 : Cut := ⟨13316,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f13316 : AnnotatedLeaf := [⟨⟨6196773729713468,[0, 7, 8, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7214716515804961,[0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39616987812756339,[8, 10, 1, 6, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19029115979653166,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t13316 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c13362 : Cut := ⟨13362,[(0,2358079250676146),(313035020527258482,314803579965265592),(0,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-1359848396685640),(0,6458161865649291)]⟩
def f13362 : AnnotatedLeaf := [⟨⟨11228221828860760,[5, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6197928098566729,[5, 2, 7, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24873507635390350,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29757936475110095,[2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t13362 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c13363 : Cut := ⟨13363,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(12916323731298582,15069044353181679),(-10878787173485114,0),(0,8610882487532388)]⟩
def f13363 : AnnotatedLeaf := [⟨⟨31003686391409085,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8809657540026466,[5, 0, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22075553700820496,[9, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨10168696405671886,[7, 1, 4, 5, 12, 0]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩]
def t13363 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) .done .done))
def c13441 : Cut := ⟨13441,[(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5650891632443131,-5381801554707744),(0,2719696793371278),(-5919981710178518,-5650891632443131),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f13441 : AnnotatedLeaf := [⟨⟨14762344823044512,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29904641413115674,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20504325324802115,[2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨6886282476965633,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t13441 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c13464 : Cut := ⟨13464,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f13464 : AnnotatedLeaf := [⟨⟨996008959887449,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2417718116507506,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨43647389078749234,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24996477882783746,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t13464 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c15249 : Cut := ⟨15249,[(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15249 : AnnotatedLeaf := [⟨⟨4752087425412035,[7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9653879834550120,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33313702150522219,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24337924627443560,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t15249 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done .done))
def c15251 : Cut := ⟨15251,[(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15251 : AnnotatedLeaf := [⟨⟨4752087425412035,[7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9653879834550120,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33313702150522219,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24337924627443560,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t15251 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done .done))
def c15290 : Cut := ⟨15290,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f15290 : AnnotatedLeaf := [⟨⟨26134683883728445,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14656815554484060,[0, 9, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14115303599438648,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17150791000276782,[0, 9, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t15290 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c13316,c13362,c13363,c13441,c13464,c15249,c15251,c15290]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13316,t13316,c13316.box),(f13362,t13362,c13362.box),(f13363,t13363,c13363.box),(f13441,t13441,c13441.box),(f13464,t13464,c13464.box),(f15249,t15249,c15249.box),(f15251,t15251,c15251.box),(f15290,t15290,c15290.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13316 : FifthStrict.CornerKernel.rawCheck f13316 t13316 c13316.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13316 : StrictCut c13316 := physical c13316 f13316 t13316 check13316
theorem check13362 : FifthStrict.CornerKernel.rawCheck f13362 t13362 c13362.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13362 : StrictCut c13362 := physical c13362 f13362 t13362 check13362
theorem check13363 : FifthStrict.CornerKernel.rawCheck f13363 t13363 c13363.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13363 : StrictCut c13363 := physical c13363 f13363 t13363 check13363
theorem check13441 : FifthStrict.CornerKernel.rawCheck f13441 t13441 c13441.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13441 : StrictCut c13441 := physical c13441 f13441 t13441 check13441
theorem check13464 : FifthStrict.CornerKernel.rawCheck f13464 t13464 c13464.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13464 : StrictCut c13464 := physical c13464 f13464 t13464 check13464
theorem check15249 : FifthStrict.CornerKernel.rawCheck f15249 t15249 c15249.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15249 : StrictCut c15249 := physical c15249 f15249 t15249 check15249
theorem check15251 : FifthStrict.CornerKernel.rawCheck f15251 t15251 c15251.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15251 : StrictCut c15251 := physical c15251 f15251 t15251 check15251
theorem check15290 : FifthStrict.CornerKernel.rawCheck f15290 t15290 c15290.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15290 : StrictCut c15290 := physical c15290 f15290 t15290 check15290
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13316
  · exact area13362
  · exact area13363
  · exact area13441
  · exact area13464
  · exact area15249
  · exact area15251
  · exact area15290
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0325
