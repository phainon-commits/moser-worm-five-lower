import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0476
def c5730 : Cut := ⟨5730,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5730 : AnnotatedLeaf := [⟨⟨5298239600195449,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨57242242222372594,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9517112215359891,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t5730 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) .done .done)))
def c5907 : Cut := ⟨5907,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5907 : AnnotatedLeaf := [⟨⟨26576056581029618,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨25227312367671615,[0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨20254225089226701,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩]
def t5907 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (0,3) .done .done) .done) .done)
def c6020 : Cut := ⟨6020,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f6020 : AnnotatedLeaf := [⟨⟨13547775164434456,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20845613148595834,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37664205724897644,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6020 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) .done .done)))
def c6216 : Cut := ⟨6216,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6216 : AnnotatedLeaf := [⟨⟨37467006211697205,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14261262511057848,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20329325315172881,[5, 0, 2, 10, 1, 11, 8]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩]
def t6216 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)
def c6242 : Cut := ⟨6242,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16800109154912736),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6242 : AnnotatedLeaf := [⟨⟨14352894262285803,[5, 9, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5019450863831173,[5, 9, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨52685248911810958,[5, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t6242 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c6513 : Cut := ⟨6513,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6513 : AnnotatedLeaf := [⟨⟨12047487777976791,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38843118115443596,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21166988144507547,[6, 2, 1, 8, 4, 12, 0]⟩,.terminal⟩]
def t6513 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (2,1) .done .done) .done))
def c6609 : Cut := ⟨6609,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6609 : AnnotatedLeaf := [⟨⟨16932424767849692,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31863634689024644,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 0 2 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23261534581053598,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t6609 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (2,3) .done .done) .done))
def c6642 : Cut := ⟨6642,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6642 : AnnotatedLeaf := [⟨⟨6517210037544423,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42755674623147619,[7, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22784709377235893,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6642 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (1,1) .done .done)))
def cuts : List Cut := [c5730,c5907,c6020,c6216,c6242,c6513,c6609,c6642]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5730,t5730,c5730.box),(f5907,t5907,c5907.box),(f6020,t6020,c6020.box),(f6216,t6216,c6216.box),(f6242,t6242,c6242.box),(f6513,t6513,c6513.box),(f6609,t6609,c6609.box),(f6642,t6642,c6642.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5730 : FifthStrict.CornerKernel.rawCheck f5730 t5730 c5730.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5730 : StrictCut c5730 := physical c5730 f5730 t5730 check5730
theorem check5907 : FifthStrict.CornerKernel.rawCheck f5907 t5907 c5907.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5907 : StrictCut c5907 := physical c5907 f5907 t5907 check5907
theorem check6020 : FifthStrict.CornerKernel.rawCheck f6020 t6020 c6020.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6020 : StrictCut c6020 := physical c6020 f6020 t6020 check6020
theorem check6216 : FifthStrict.CornerKernel.rawCheck f6216 t6216 c6216.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6216 : StrictCut c6216 := physical c6216 f6216 t6216 check6216
theorem check6242 : FifthStrict.CornerKernel.rawCheck f6242 t6242 c6242.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6242 : StrictCut c6242 := physical c6242 f6242 t6242 check6242
theorem check6513 : FifthStrict.CornerKernel.rawCheck f6513 t6513 c6513.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6513 : StrictCut c6513 := physical c6513 f6513 t6513 check6513
theorem check6609 : FifthStrict.CornerKernel.rawCheck f6609 t6609 c6609.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6609 : StrictCut c6609 := physical c6609 f6609 t6609 check6609
theorem check6642 : FifthStrict.CornerKernel.rawCheck f6642 t6642 c6642.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6642 : StrictCut c6642 := physical c6642 f6642 t6642 check6642
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5730
  · exact area5907
  · exact area6020
  · exact area6216
  · exact area6242
  · exact area6513
  · exact area6609
  · exact area6642
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0476
