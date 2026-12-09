import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0104
def c15461 : Cut := ⟨15461,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15461 : AnnotatedLeaf := [⟨⟨18006655921002608,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15260319218942726,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23248407272686957,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15542211625295643,[0, 9, 6, 2, 7, 1, 4, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t15461 : CornerProof.Search := (.branch (1,0) .done .done)
def c15538 : Cut := ⟨15538,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-8610882487532389,0)]⟩
def f15538 : AnnotatedLeaf := [⟨⟨31839959734157918,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5674179205684307,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨17436674659612669,[5, 10, 1, 7, 0]⟩,.terminal⟩,⟨⟨17106780438473039,[0, 5, 11, 7, 12]⟩,.terminal⟩]
def t15538 : CornerProof.Search := (.branch (1,0) .done .done)
def c15539 : Cut := ⟨15539,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-8610882487532389,0)]⟩
def f15539 : AnnotatedLeaf := [⟨⟨31839959734157918,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5674179205684307,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨17436674659612669,[5, 10, 1, 7, 0]⟩,.terminal⟩,⟨⟨17106780438473039,[0, 5, 11, 7, 12]⟩,.terminal⟩]
def t15539 : CornerProof.Search := (.branch (1,0) .done .done)
def c15547 : Cut := ⟨15547,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f15547 : AnnotatedLeaf := [⟨⟨13466772268615066,[0, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨9333582541668717,[11, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨30189769205440895,[0, 2, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19067470022203256,[0, 5, 1, 3, 7]⟩,.terminal⟩]
def t15547 : CornerProof.Search := (.branch (2,3) .done .done)
def c15563 : Cut := ⟨15563,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15563 : AnnotatedLeaf := [⟨⟨1236949953447751,[0, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11153466315290991,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14483682744148632,[0, 9, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨45183495025040559,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15563 : CornerProof.Search := (.branch (2,1) .done .done)
def c15658 : Cut := ⟨15658,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f15658 : AnnotatedLeaf := [⟨⟨14419097753268902,[4, 7, 9, 8, 5, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨1512690732177007,[4, 7, 12, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨15360576696522585,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨40765228855959440,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t15658 : CornerProof.Search := (.branch (0,1) .done .done)
def c15698 : Cut := ⟨15698,[(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,226375608064910089),(19037877553598947,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-2152720621883098,0)]⟩
def f15698 : AnnotatedLeaf := [⟨⟨602635529222512,[0, 2, 12, 9, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨30991151108235059,[0, 2, 12, 3, 1, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37521588686259431,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨2942218714210932,[0, 8, 3, 1, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t15698 : CornerProof.Search := (.branch (2,3) .done .done)
def c15741 : Cut := ⟨15741,[(63668139768255964,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f15741 : AnnotatedLeaf := [⟨⟨7009880771338782,[0, 9, 7, 8, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨13109235444256559,[0, 9, 7, 8, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21500856536630295,[0, 9, 7, 8, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30437621285702298,[0, 9, 7, 8, 10, 3, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15741 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c15461,c15538,c15539,c15547,c15563,c15658,c15698,c15741]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15461,t15461,c15461.box),(f15538,t15538,c15538.box),(f15539,t15539,c15539.box),(f15547,t15547,c15547.box),(f15563,t15563,c15563.box),(f15658,t15658,c15658.box),(f15698,t15698,c15698.box),(f15741,t15741,c15741.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15461 : FifthStrict.CornerKernel.rawCheck f15461 t15461 c15461.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15461 : StrictCut c15461 := physical c15461 f15461 t15461 check15461
theorem check15538 : FifthStrict.CornerKernel.rawCheck f15538 t15538 c15538.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15538 : StrictCut c15538 := physical c15538 f15538 t15538 check15538
theorem check15539 : FifthStrict.CornerKernel.rawCheck f15539 t15539 c15539.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15539 : StrictCut c15539 := physical c15539 f15539 t15539 check15539
theorem check15547 : FifthStrict.CornerKernel.rawCheck f15547 t15547 c15547.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15547 : StrictCut c15547 := physical c15547 f15547 t15547 check15547
theorem check15563 : FifthStrict.CornerKernel.rawCheck f15563 t15563 c15563.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15563 : StrictCut c15563 := physical c15563 f15563 t15563 check15563
theorem check15658 : FifthStrict.CornerKernel.rawCheck f15658 t15658 c15658.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15658 : StrictCut c15658 := physical c15658 f15658 t15658 check15658
theorem check15698 : FifthStrict.CornerKernel.rawCheck f15698 t15698 c15698.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15698 : StrictCut c15698 := physical c15698 f15698 t15698 check15698
theorem check15741 : FifthStrict.CornerKernel.rawCheck f15741 t15741 c15741.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15741 : StrictCut c15741 := physical c15741 f15741 t15741 check15741
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15461
  · exact area15538
  · exact area15539
  · exact area15547
  · exact area15563
  · exact area15658
  · exact area15698
  · exact area15741
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0104
