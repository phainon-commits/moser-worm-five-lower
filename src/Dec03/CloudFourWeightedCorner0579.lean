import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0579
def c18795 : Cut := ⟨18795,[(9432317002704587,14148475504056880),(424454265121706416,452751216129820178),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(9447289569175756,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f18795 : AnnotatedLeaf := [⟨⟨15865171816218597,[4, 12, 9, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨147199181043085,[4, 12, 9, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨42309073977149122,[9, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12949023539530588,[8, 9, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨787125523986542,[9, 0, 1, 11, 8, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t18795 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done)
def c18815 : Cut := ⟨18815,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-5439393586742557,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,0)]⟩
def f18815 : AnnotatedLeaf := [⟨⟨15897110263911998,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11024534826353898,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13461542904900545,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10716840541131037,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20957565501630455,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t18815 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (0,3) .done .done)))
def c18847 : Cut := ⟨18847,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f18847 : AnnotatedLeaf := [⟨⟨3711899599084050,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3131935622731284,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14313047205416364,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1279547810206539,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49621163800489697,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t18847 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c18966 : Cut := ⟨18966,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-316747168992221),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f18966 : AnnotatedLeaf := [⟨⟨16106051129715354,[0, 9, 8, 5, 1, 7, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15922012071374814,[0, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14016006851644793,[0, 8, 5, 1, 3, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11055977517800318,[0, 8, 5, 1, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14957546467392656,[0, 2, 1, 7, 4]⟩,.terminal⟩]
def t18966 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) .done .done)))
def c18968 : Cut := ⟨18968,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-17198957305399892,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f18968 : AnnotatedLeaf := [⟨⟨19932883023635463,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13506165290584473,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14584295119862811,[5, 10, 1, 7, 0]⟩,.terminal⟩,⟨⟨9335459425820623,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨14698791178024564,[0, 5, 11, 7, 12]⟩,.terminal⟩]
def t18968 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c18970 : Cut := ⟨18970,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f18970 : AnnotatedLeaf := [⟨⟨19932883023635463,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13506165290584473,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14584295119862811,[5, 10, 1, 7, 0]⟩,.terminal⟩,⟨⟨9335459425820623,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨14698791178024564,[0, 5, 11, 7, 12]⟩,.terminal⟩]
def t18970 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c18973 : Cut := ⟨18973,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f18973 : AnnotatedLeaf := [⟨⟨19932883023635463,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13506165290584473,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14584295119862811,[5, 10, 1, 7, 0]⟩,.terminal⟩,⟨⟨9335459425820623,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨14698791178024564,[0, 5, 11, 7, 12]⟩,.terminal⟩]
def t18973 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c19230 : Cut := ⟨19230,[(11790396253380733,14148475504056880),(141484755040568805,162707468296654125),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,13905707643932591),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f19230 : AnnotatedLeaf := [⟨⟨11083787785931286,[0, 9, 2, 1, 3, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8340526285812160,[0, 9, 2, 3, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨32735538278239818,[0, 9, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14145970288539570,[0, 9, 8, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5751771399405100,[0, 9, 2, 10, 1, 3, 6, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19230 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)
def cuts : List Cut := [c18795,c18815,c18847,c18966,c18968,c18970,c18973,c19230]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18795,t18795,c18795.box),(f18815,t18815,c18815.box),(f18847,t18847,c18847.box),(f18966,t18966,c18966.box),(f18968,t18968,c18968.box),(f18970,t18970,c18970.box),(f18973,t18973,c18973.box),(f19230,t19230,c19230.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18795 : FifthStrict.CornerKernel.rawCheck f18795 t18795 c18795.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18795 : StrictCut c18795 := physical c18795 f18795 t18795 check18795
theorem check18815 : FifthStrict.CornerKernel.rawCheck f18815 t18815 c18815.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18815 : StrictCut c18815 := physical c18815 f18815 t18815 check18815
theorem check18847 : FifthStrict.CornerKernel.rawCheck f18847 t18847 c18847.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18847 : StrictCut c18847 := physical c18847 f18847 t18847 check18847
theorem check18966 : FifthStrict.CornerKernel.rawCheck f18966 t18966 c18966.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18966 : StrictCut c18966 := physical c18966 f18966 t18966 check18966
theorem check18968 : FifthStrict.CornerKernel.rawCheck f18968 t18968 c18968.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18968 : StrictCut c18968 := physical c18968 f18968 t18968 check18968
theorem check18970 : FifthStrict.CornerKernel.rawCheck f18970 t18970 c18970.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18970 : StrictCut c18970 := physical c18970 f18970 t18970 check18970
theorem check18973 : FifthStrict.CornerKernel.rawCheck f18973 t18973 c18973.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18973 : StrictCut c18973 := physical c18973 f18973 t18973 check18973
theorem check19230 : FifthStrict.CornerKernel.rawCheck f19230 t19230 c19230.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19230 : StrictCut c19230 := physical c19230 f19230 t19230 check19230
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18795
  · exact area18815
  · exact area18847
  · exact area18966
  · exact area18968
  · exact area18970
  · exact area18973
  · exact area19230
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0579
