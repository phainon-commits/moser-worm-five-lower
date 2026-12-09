import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0605
def c6943 : Cut := ⟨6943,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6943 : AnnotatedLeaf := [⟨⟨37687986570057998,[7, 1, 3, 4, 0, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨291616074556793,[0, 9, 6, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2713375903935647,[0, 6, 7, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1064045453011729,[0, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2457765712118919,[0, 9, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27842804324246847,[0, 7, 1, 3, 5]⟩,.terminal⟩]
def t6943 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def c6981 : Cut := ⟨6981,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6981 : AnnotatedLeaf := [⟨⟨10449436178750573,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9747620649151851,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2792863569954232,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7545235555557210,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21353579266656129,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20168858817857938,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t6981 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c7097 : Cut := ⟨7097,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7097 : AnnotatedLeaf := [⟨⟨14033984875103270,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3913782643637955,[4, 7, 2, 1, 11]⟩,.terminal⟩,⟨⟨6613548669486078,[4, 7, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4816670638904355,[9, 8, 5, 1, 12]⟩,.terminal⟩,⟨⟨4581057510317059,[4, 9, 8, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38098549700479216,[8, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t7097 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
def c7122 : Cut := ⟨7122,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16416362834984049,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7122 : AnnotatedLeaf := [⟨⟨94072702320062,[4, 0, 8, 1, 11]⟩,.terminal⟩,⟨⟨3552838084290497,[8, 5, 1, 11, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4569653387242837,[8, 1, 11, 4, 9]⟩,.terminal⟩,⟨⟨18129630942326842,[8, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18469716917849688,[4, 9, 2, 1, 6]⟩,.terminal⟩,⟨⟨27241682003898008,[0, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t7122 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
def c7446 : Cut := ⟨7446,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-7534522176590841,-6996342021120067),(-16318180760227671,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f7446 : AnnotatedLeaf := [⟨⟨2786887617507884,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨516702741049423,[0, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4866458180169844,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨157190614974790,[2, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24159655605283532,[4, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨39570699278942460,[2, 7, 1, 3, 4, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t7446 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def c7698 : Cut := ⟨7698,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7698 : AnnotatedLeaf := [⟨⟨20870209957133297,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4574032399294495,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9808554433976322,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17912007352397075,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14547861301655621,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4344928593471125,[0, 6, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t7698 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c7763 : Cut := ⟨7763,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f7763 : AnnotatedLeaf := [⟨⟨7924047803791744,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6249238221610911,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26146080846954770,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2932162572559780,[0, 9, 6, 2, 7, 11, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨10068810457046887,[0, 9, 6, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18737254135963841,[0, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t7763 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)
def c7872 : Cut := ⟨7872,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7872 : AnnotatedLeaf := [⟨⟨20327314743856720,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨284197528501993,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨35001206982048339,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9220146225322333,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2453425678318823,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4771302879879726,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7872 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))
def cuts : List Cut := [c6943,c6981,c7097,c7122,c7446,c7698,c7763,c7872]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6943,t6943,c6943.box),(f6981,t6981,c6981.box),(f7097,t7097,c7097.box),(f7122,t7122,c7122.box),(f7446,t7446,c7446.box),(f7698,t7698,c7698.box),(f7763,t7763,c7763.box),(f7872,t7872,c7872.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6943 : FifthStrict.CornerKernel.rawCheck f6943 t6943 c6943.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6943 : StrictCut c6943 := physical c6943 f6943 t6943 check6943
theorem check6981 : FifthStrict.CornerKernel.rawCheck f6981 t6981 c6981.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6981 : StrictCut c6981 := physical c6981 f6981 t6981 check6981
theorem check7097 : FifthStrict.CornerKernel.rawCheck f7097 t7097 c7097.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7097 : StrictCut c7097 := physical c7097 f7097 t7097 check7097
theorem check7122 : FifthStrict.CornerKernel.rawCheck f7122 t7122 c7122.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7122 : StrictCut c7122 := physical c7122 f7122 t7122 check7122
theorem check7446 : FifthStrict.CornerKernel.rawCheck f7446 t7446 c7446.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7446 : StrictCut c7446 := physical c7446 f7446 t7446 check7446
theorem check7698 : FifthStrict.CornerKernel.rawCheck f7698 t7698 c7698.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7698 : StrictCut c7698 := physical c7698 f7698 t7698 check7698
theorem check7763 : FifthStrict.CornerKernel.rawCheck f7763 t7763 c7763.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7763 : StrictCut c7763 := physical c7763 f7763 t7763 check7763
theorem check7872 : FifthStrict.CornerKernel.rawCheck f7872 t7872 c7872.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7872 : StrictCut c7872 := physical c7872 f7872 t7872 check7872
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6943
  · exact area6981
  · exact area7097
  · exact area7122
  · exact area7446
  · exact area7698
  · exact area7763
  · exact area7872
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0605
