import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0826
def c32231 : Cut := ⟨32231,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389)]⟩
def f32231 : AnnotatedLeaf := [⟨⟨15402063552657482,[0, 5, 9, 3, 4, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28868726640550918,[0, 2, 9, 3, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27786803844719534,[0, 11, 5, 3, 7]⟩,.terminal⟩]
def t32231 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done .done) .done))) .done)
def c32387 : Cut := ⟨32387,[(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-6836491616234148,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f32387 : AnnotatedLeaf := [⟨⟨46190741988362471,[9, 7, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22501897299810269,[9, 7, 8, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨3364954749755195,[0, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t32387 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) .done .done)))))
def c32467 : Cut := ⟨32467,[(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]⟩
def f32467 : AnnotatedLeaf := [⟨⟨25903232415585739,[0, 9, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15833490470020724,[0, 9, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨30320871152321471,[4, 7, 0, 9, 2, 10, 1, 6]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩]
def t32467 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done) .done)
def c32498 : Cut := ⟨32498,[(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32498 : AnnotatedLeaf := [⟨⟨368511542740706,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨47187635984489852,[0, 9, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24501446510697377,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32498 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done))) .done)
def c32664 : Cut := ⟨32664,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]⟩
def f32664 : AnnotatedLeaf := [⟨⟨19264102586253805,[0, 9, 2, 5, 3, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨19399223257211470,[0, 9, 2, 5, 3, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨33394268194462660,[0, 8, 5, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32664 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done))
def c32829 : Cut := ⟨32829,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f32829 : AnnotatedLeaf := [⟨⟨25941838352455470,[12, 0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨14505644039797630,[12, 0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨31610111645674835,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def t32829 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) .done .done)))))
def c32959 : Cut := ⟨32959,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f32959 : AnnotatedLeaf := [⟨⟨30233386243572805,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6940158138587940,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34884049655767189,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32959 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,3) (.branch (2,1) .done .done) .done)) .done))
def c33197 : Cut := ⟨33197,[(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f33197 : AnnotatedLeaf := [⟨⟨23538901842558528,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1709684304773686,[0, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46809007890595721,[2, 7, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t33197 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)))
def cuts : List Cut := [c32231,c32387,c32467,c32498,c32664,c32829,c32959,c33197]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32231,t32231,c32231.box),(f32387,t32387,c32387.box),(f32467,t32467,c32467.box),(f32498,t32498,c32498.box),(f32664,t32664,c32664.box),(f32829,t32829,c32829.box),(f32959,t32959,c32959.box),(f33197,t33197,c33197.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32231 : FifthStrict.CornerKernel.rawCheck f32231 t32231 c32231.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32231 : StrictCut c32231 := physical c32231 f32231 t32231 check32231
theorem check32387 : FifthStrict.CornerKernel.rawCheck f32387 t32387 c32387.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32387 : StrictCut c32387 := physical c32387 f32387 t32387 check32387
theorem check32467 : FifthStrict.CornerKernel.rawCheck f32467 t32467 c32467.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32467 : StrictCut c32467 := physical c32467 f32467 t32467 check32467
theorem check32498 : FifthStrict.CornerKernel.rawCheck f32498 t32498 c32498.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32498 : StrictCut c32498 := physical c32498 f32498 t32498 check32498
theorem check32664 : FifthStrict.CornerKernel.rawCheck f32664 t32664 c32664.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32664 : StrictCut c32664 := physical c32664 f32664 t32664 check32664
theorem check32829 : FifthStrict.CornerKernel.rawCheck f32829 t32829 c32829.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32829 : StrictCut c32829 := physical c32829 f32829 t32829 check32829
theorem check32959 : FifthStrict.CornerKernel.rawCheck f32959 t32959 c32959.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32959 : StrictCut c32959 := physical c32959 f32959 t32959 check32959
theorem check33197 : FifthStrict.CornerKernel.rawCheck f33197 t33197 c33197.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33197 : StrictCut c33197 := physical c33197 f33197 t33197 check33197
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32231
  · exact area32387
  · exact area32467
  · exact area32498
  · exact area32664
  · exact area32829
  · exact area32959
  · exact area33197
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0826
