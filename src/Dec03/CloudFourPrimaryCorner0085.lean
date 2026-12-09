import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0085
def c1250 : Cut := ⟨1250,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-8009227518049544,-7534522176590841),(9518938776799473,10198862975142293),(-11839963420357035,-10857656284033490),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f1250 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t1250 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)
def c1259 : Cut := ⟨1259,[(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f1259 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t1259 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (2,3) .done .done) .done))
def c1263 : Cut := ⟨1263,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(9518938776799473,10198862975142293),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f1263 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t1263 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def c1269 : Cut := ⟨1269,[(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-807270233206162)]⟩
def f1269 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 3, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t1269 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c1274 : Cut := ⟨1274,[(66026219018932111,68384298269608258),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-11974508459224729,-11839963420357035),(2549715743785573,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f1274 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1274 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (0,1) .done .done) .done))
def c1276 : Cut := ⟨1276,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647)]⟩
def f1276 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t1276 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c1283 : Cut := ⟨1283,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-13669713979426793),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f1283 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 3, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1283 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def c1290 : Cut := ⟨1290,[(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(21077650148627406,21757574346970226),(-10166328521074207,-8610882487532389),(19037877553598947,21757574346970226),(-17018497708043186,-14247727572881734),(10878787173485113,11218749272656522),(-4843621399236970,-4305441243766195)]⟩
def f1290 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 8, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t1290 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def cuts : List Cut := [c1250,c1259,c1263,c1269,c1274,c1276,c1283,c1290]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1250,t1250,c1250.box),(f1259,t1259,c1259.box),(f1263,t1263,c1263.box),(f1269,t1269,c1269.box),(f1274,t1274,c1274.box),(f1276,t1276,c1276.box),(f1283,t1283,c1283.box),(f1290,t1290,c1290.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1250 : FifthStrict.CornerKernel.rawCheck f1250 t1250 c1250.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1250 : StrictCut c1250 := physical c1250 f1250 t1250 check1250
theorem check1259 : FifthStrict.CornerKernel.rawCheck f1259 t1259 c1259.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1259 : StrictCut c1259 := physical c1259 f1259 t1259 check1259
theorem check1263 : FifthStrict.CornerKernel.rawCheck f1263 t1263 c1263.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1263 : StrictCut c1263 := physical c1263 f1263 t1263 check1263
theorem check1269 : FifthStrict.CornerKernel.rawCheck f1269 t1269 c1269.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1269 : StrictCut c1269 := physical c1269 f1269 t1269 check1269
theorem check1274 : FifthStrict.CornerKernel.rawCheck f1274 t1274 c1274.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1274 : StrictCut c1274 := physical c1274 f1274 t1274 check1274
theorem check1276 : FifthStrict.CornerKernel.rawCheck f1276 t1276 c1276.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1276 : StrictCut c1276 := physical c1276 f1276 t1276 check1276
theorem check1283 : FifthStrict.CornerKernel.rawCheck f1283 t1283 c1283.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1283 : StrictCut c1283 := physical c1283 f1283 t1283 check1283
theorem check1290 : FifthStrict.CornerKernel.rawCheck f1290 t1290 c1290.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1290 : StrictCut c1290 := physical c1290 f1290 t1290 check1290
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1250
  · exact area1259
  · exact area1263
  · exact area1269
  · exact area1274
  · exact area1276
  · exact area1283
  · exact area1290
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0085
