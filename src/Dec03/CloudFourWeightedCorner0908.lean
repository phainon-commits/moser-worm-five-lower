import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0908
def c2858 : Cut := ⟨2858,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-6799241983428197,-5439393586742557),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2858 : AnnotatedLeaf := [⟨⟨27005685357789174,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨45051908680138761,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t2858 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done)) .done)
def c5504 : Cut := ⟨5504,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f5504 : AnnotatedLeaf := [⟨⟨27058679034460457,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨44998915003467478,[0, 9, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t5504 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (2,3) (.branch (1,1) (.branch (0,3) .done (.branch (2,1) .done .done)) .done) .done) .done))
def c6373 : Cut := ⟨6373,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f6373 : AnnotatedLeaf := [⟨⟨32376875639141297,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨39680718398786638,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t6373 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done)) .done)
def c7791 : Cut := ⟨7791,[(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f7791 : AnnotatedLeaf := [⟨⟨7948455944677806,[4, 12, 0, 2, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨64109138093250129,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t7791 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,3) (.branch (1,3) (.branch (2,1) .done .done) .done) .done))) .done)
def c8437 : Cut := ⟨8437,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8437 : AnnotatedLeaf := [⟨⟨44527883734613579,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27529710303314356,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8437 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done (.branch (2,0) .done .done))) .done) .done))
def c8944 : Cut := ⟨8944,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8944 : AnnotatedLeaf := [⟨⟨34519774378611461,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨37537819659316474,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t8944 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done (.branch (1,3) (.branch (2,0) .done .done) .done)) .done)) .done)
def c9244 : Cut := ⟨9244,[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9244 : AnnotatedLeaf := [⟨⟨41997194658922132,[8, 10, 1, 3, 6, 12, 0, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30060399379005803,[2, 1, 3, 6, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t9244 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (1,1) .done .done) .done) .done))) .done)
def c9611 : Cut := ⟨9611,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f9611 : AnnotatedLeaf := [⟨⟨16063383018039329,[0, 6, 2, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨55994211019888606,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t9611 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (1,3) (.branch (1,1) (.branch (2,3) .done .done) .done) .done) .done)))
def cuts : List Cut := [c2858,c5504,c6373,c7791,c8437,c8944,c9244,c9611]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2858,t2858,c2858.box),(f5504,t5504,c5504.box),(f6373,t6373,c6373.box),(f7791,t7791,c7791.box),(f8437,t8437,c8437.box),(f8944,t8944,c8944.box),(f9244,t9244,c9244.box),(f9611,t9611,c9611.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2858 : FifthStrict.CornerKernel.rawCheck f2858 t2858 c2858.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2858 : StrictCut c2858 := physical c2858 f2858 t2858 check2858
theorem check5504 : FifthStrict.CornerKernel.rawCheck f5504 t5504 c5504.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5504 : StrictCut c5504 := physical c5504 f5504 t5504 check5504
theorem check6373 : FifthStrict.CornerKernel.rawCheck f6373 t6373 c6373.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6373 : StrictCut c6373 := physical c6373 f6373 t6373 check6373
theorem check7791 : FifthStrict.CornerKernel.rawCheck f7791 t7791 c7791.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7791 : StrictCut c7791 := physical c7791 f7791 t7791 check7791
theorem check8437 : FifthStrict.CornerKernel.rawCheck f8437 t8437 c8437.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8437 : StrictCut c8437 := physical c8437 f8437 t8437 check8437
theorem check8944 : FifthStrict.CornerKernel.rawCheck f8944 t8944 c8944.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8944 : StrictCut c8944 := physical c8944 f8944 t8944 check8944
theorem check9244 : FifthStrict.CornerKernel.rawCheck f9244 t9244 c9244.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9244 : StrictCut c9244 := physical c9244 f9244 t9244 check9244
theorem check9611 : FifthStrict.CornerKernel.rawCheck f9611 t9611 c9611.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9611 : StrictCut c9611 := physical c9611 f9611 t9611 check9611
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2858
  · exact area5504
  · exact area6373
  · exact area7791
  · exact area8437
  · exact area8944
  · exact area9244
  · exact area9611
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0908
