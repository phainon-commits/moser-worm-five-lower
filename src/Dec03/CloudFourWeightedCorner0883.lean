import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0883
def c5446 : Cut := ⟨5446,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5446 : AnnotatedLeaf := [⟨⟨8205559890163330,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21200680834327802,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13815740062838941,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7707402395918666,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14608511155203167,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6519699699476028,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5446 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)))
def c6030 : Cut := ⟨6030,[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f6030 : AnnotatedLeaf := [⟨⟨5608641316305978,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3611807929639880,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨13707120099005318,[2, 10, 3, 6, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨22528920937716046,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7782836976884018,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18818266778376693,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t6030 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)) .done)
def c6248 : Cut := ⟨6248,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16800101949153332),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6248 : AnnotatedLeaf := [⟨⟨7127206826458662,[2, 1, 11, 5, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9289470467865767,[2, 10, 1, 5, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4926788905181258,[4, 12, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8615658032519657,[2, 7, 1, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24812307823737245,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17286161982165344,[4, 6, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6248 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (2,0) .done (.branch (0,0) .done (.branch (2,3) .done .done)))) .done)
def c6264 : Cut := ⟨6264,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6264 : AnnotatedLeaf := [⟨⟨6007843179897939,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨44783722547410,[4, 6, 2, 1, 11]⟩,.terminal⟩,⟨⟨2858015302578722,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13269469110055462,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26532901451067282,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23344581271781118,[9, 7, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t6264 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done) .done)
def c6644 : Cut := ⟨6644,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6644 : AnnotatedLeaf := [⟨⟨419432123219462,[0, 7, 10, 3, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1959259818908575,[0, 6, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨973825165845569,[0, 6, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36298961872013392,[7, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22127116768146868,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10278998289794067,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t6644 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (2,1) .done (.branch (1,1) .done .done)) (.branch (1,1) .done .done)))
def c6658 : Cut := ⟨6658,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6658 : AnnotatedLeaf := [⟨⟨11604427825976536,[0, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31263221199829479,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3227662334970820,[7, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5105841073611215,[0, 7, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8369742397602808,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12486699205937075,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t6658 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done))
def c6944 : Cut := ⟨6944,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6944 : AnnotatedLeaf := [⟨⟨23519484554750722,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12067036642951311,[0, 2, 10, 1, 3, 5, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2461327012131289,[0, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18832133162667115,[0, 9, 6, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8902881908197847,[0, 6, 7, 1, 3, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6274730757229649,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t6944 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) (.branch (0,1) .done (.branch (0,3) .done .done))))
def c7024 : Cut := ⟨7024,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7024 : AnnotatedLeaf := [⟨⟨842339150172606,[5, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12586997743758538,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 3 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10331420312961429,[4, 6, 2, 1, 11, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20148362375373457,[4, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10376584931995327,[6, 2, 10, 1, 11, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17771889523666576,[4, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t7024 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,3) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)) .done)
def cuts : List Cut := [c5446,c6030,c6248,c6264,c6644,c6658,c6944,c7024]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5446,t5446,c5446.box),(f6030,t6030,c6030.box),(f6248,t6248,c6248.box),(f6264,t6264,c6264.box),(f6644,t6644,c6644.box),(f6658,t6658,c6658.box),(f6944,t6944,c6944.box),(f7024,t7024,c7024.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5446 : FifthStrict.CornerKernel.rawCheck f5446 t5446 c5446.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5446 : StrictCut c5446 := physical c5446 f5446 t5446 check5446
theorem check6030 : FifthStrict.CornerKernel.rawCheck f6030 t6030 c6030.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6030 : StrictCut c6030 := physical c6030 f6030 t6030 check6030
theorem check6248 : FifthStrict.CornerKernel.rawCheck f6248 t6248 c6248.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6248 : StrictCut c6248 := physical c6248 f6248 t6248 check6248
theorem check6264 : FifthStrict.CornerKernel.rawCheck f6264 t6264 c6264.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6264 : StrictCut c6264 := physical c6264 f6264 t6264 check6264
theorem check6644 : FifthStrict.CornerKernel.rawCheck f6644 t6644 c6644.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6644 : StrictCut c6644 := physical c6644 f6644 t6644 check6644
theorem check6658 : FifthStrict.CornerKernel.rawCheck f6658 t6658 c6658.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6658 : StrictCut c6658 := physical c6658 f6658 t6658 check6658
theorem check6944 : FifthStrict.CornerKernel.rawCheck f6944 t6944 c6944.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6944 : StrictCut c6944 := physical c6944 f6944 t6944 check6944
theorem check7024 : FifthStrict.CornerKernel.rawCheck f7024 t7024 c7024.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7024 : StrictCut c7024 := physical c7024 f7024 t7024 check7024
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5446
  · exact area6030
  · exact area6248
  · exact area6264
  · exact area6644
  · exact area6658
  · exact area6944
  · exact area7024
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0883
