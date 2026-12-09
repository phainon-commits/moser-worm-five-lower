import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0535
def c18600 : Cut := ⟨18600,[(66026219018932111,75458536021636699),(325414936593308252,328952055469322472),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]⟩
def f18600 : AnnotatedLeaf := [⟨⟨22775929807920717,[7, 9, 1, 0, 11, 6]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17223485782467996,[0, 11, 6, 7, 8, 1, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20467802428860833,[0, 6, 2, 9, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11590376018678388,[0, 2, 7, 8, 1, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t18600 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))
def c18607 : Cut := ⟨18607,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-84302340992793),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18607 : AnnotatedLeaf := [⟨⟨31545712476846446,[10, 0, 6, 2, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9404658134815096,[2, 7, 1, 10, 4, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16950081328347182,[2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨14157142097919210,[0, 2, 1, 9, 8, 10]⟩,(.rotate 1 .terminal)⟩]
def t18607 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c18634 : Cut := ⟨18634,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f18634 : AnnotatedLeaf := [⟨⟨30942093073234939,[0, 7, 12, 3, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9716994082015504,[0, 2, 9, 3, 5, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17916837715301400,[11, 7, 8, 3, 5]⟩,.terminal⟩,⟨⟨13481669167376091,[11, 2, 1, 5]⟩,.terminal⟩]
def t18634 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (1,1) .done .done)) .done)
def c18712 : Cut := ⟨18712,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18712 : AnnotatedLeaf := [⟨⟨37052529057293599,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 3]⟩,(.cut 0 6 true (.side 0 true) (.cut 2 6 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14670806098170460,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9490992788190135,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10843266094273740,[4, 0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t18712 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c18864 : Cut := ⟨18864,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f18864 : AnnotatedLeaf := [⟨⟨10245863881687556,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26033017555959849,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22541700018717675,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13237012581562854,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t18864 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,0) .done .done) .done))
def c18896 : Cut := ⟨18896,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]⟩
def f18896 : AnnotatedLeaf := [⟨⟨20593418970801853,[6, 7, 12, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1593313306421752,[2, 7, 1, 8, 10, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32272577787933560,[10, 0, 6, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨17598283972770769,[4, 0, 2, 1, 8]⟩,.terminal⟩]
def t18896 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)
def c18918 : Cut := ⟨18918,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18918 : AnnotatedLeaf := [⟨⟨7517536320661118,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38245224442066713,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨2072379933280535,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24222453341919568,[0, 9, 6, 2, 10, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t18918 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)
def c18975 : Cut := ⟨18975,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f18975 : AnnotatedLeaf := [⟨⟨23293031531868329,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨22191699301424966,[0, 5, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7740614893932251,[0, 9, 5, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18832248310702388,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t18975 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def cuts : List Cut := [c18600,c18607,c18634,c18712,c18864,c18896,c18918,c18975]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18600,t18600,c18600.box),(f18607,t18607,c18607.box),(f18634,t18634,c18634.box),(f18712,t18712,c18712.box),(f18864,t18864,c18864.box),(f18896,t18896,c18896.box),(f18918,t18918,c18918.box),(f18975,t18975,c18975.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18600 : FifthStrict.CornerKernel.rawCheck f18600 t18600 c18600.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18600 : StrictCut c18600 := physical c18600 f18600 t18600 check18600
theorem check18607 : FifthStrict.CornerKernel.rawCheck f18607 t18607 c18607.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18607 : StrictCut c18607 := physical c18607 f18607 t18607 check18607
theorem check18634 : FifthStrict.CornerKernel.rawCheck f18634 t18634 c18634.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18634 : StrictCut c18634 := physical c18634 f18634 t18634 check18634
theorem check18712 : FifthStrict.CornerKernel.rawCheck f18712 t18712 c18712.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18712 : StrictCut c18712 := physical c18712 f18712 t18712 check18712
theorem check18864 : FifthStrict.CornerKernel.rawCheck f18864 t18864 c18864.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18864 : StrictCut c18864 := physical c18864 f18864 t18864 check18864
theorem check18896 : FifthStrict.CornerKernel.rawCheck f18896 t18896 c18896.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18896 : StrictCut c18896 := physical c18896 f18896 t18896 check18896
theorem check18918 : FifthStrict.CornerKernel.rawCheck f18918 t18918 c18918.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18918 : StrictCut c18918 := physical c18918 f18918 t18918 check18918
theorem check18975 : FifthStrict.CornerKernel.rawCheck f18975 t18975 c18975.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18975 : StrictCut c18975 := physical c18975 f18975 t18975 check18975
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18600
  · exact area18607
  · exact area18634
  · exact area18712
  · exact area18864
  · exact area18896
  · exact area18918
  · exact area18975
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0535
