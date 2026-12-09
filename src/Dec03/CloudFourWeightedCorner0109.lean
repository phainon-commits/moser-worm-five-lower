import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0109
def c18229 : Cut := ⟨18229,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f18229 : AnnotatedLeaf := [⟨⟨26545805892849580,[0, 9, 8, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17146084198229517,[0, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15082339354651986,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13283364592196851,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t18229 : CornerProof.Search := (.branch (2,0) .done .done)
def c18372 : Cut := ⟨18372,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,10611356628042660),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-1359848396685640),(0,6458161865649291)]⟩
def f18372 : AnnotatedLeaf := [⟨⟨26869446641202416,[4, 2, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21905866497599678,[2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1450606773845057,[2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21831674125280783,[4, 9, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18372 : CornerProof.Search := (.branch (0,0) .done .done)
def c18373 : Cut := ⟨18373,[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16321256898917150),(-5439393586742557,0),(0,6458161865649291)]⟩
def f18373 : AnnotatedLeaf := [⟨⟨7452130947107120,[4, 2, 7, 1, 11]⟩,.terminal⟩,⟨⟨6333086527703671,[4, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19526207040535185,[2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38746169522581958,[5, 2, 7, 10, 1, 11]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩]
def t18373 : CornerProof.Search := (.branch (2,0) .done .done)
def c18393 : Cut := ⟨18393,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]⟩
def f18393 : AnnotatedLeaf := [⟨⟨23428460897558853,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3567800912197228,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22914432646169741,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22146899582002112,[4, 0, 2, 10, 1, 11, 3]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t18393 : CornerProof.Search := (.branch (2,0) .done .done)
def c18394 : Cut := ⟨18394,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4239187888928022,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f18394 : AnnotatedLeaf := [⟨⟨22224170470911090,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18891778908189604,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14156537750878014,[4, 9, 2, 1, 8]⟩,.terminal⟩,⟨⟨16785106907949227,[5, 9, 2, 1]⟩,.terminal⟩]
def t18394 : CornerProof.Search := (.branch (2,1) .done .done)
def c18637 : Cut := ⟨18637,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18637 : AnnotatedLeaf := [⟨⟨7094786385518742,[0, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨17035399825531098,[0, 7, 12, 3, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2533435478830608,[0, 7, 8, 3, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨45393972348047486,[0, 7, 1, 5, 10]⟩,.terminal⟩]
def t18637 : CornerProof.Search := (.branch (2,1) .done .done)
def c18651 : Cut := ⟨18651,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f18651 : AnnotatedLeaf := [⟨⟨2107386235112481,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36720736550896634,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17181720768618049,[2, 7, 1, 11, 8, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨16047750483300771,[2, 7, 10, 1, 11, 5, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t18651 : CornerProof.Search := (.branch (1,3) .done .done)
def c18678 : Cut := ⟨18678,[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f18678 : AnnotatedLeaf := [⟨⟨43802394287209648,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9202878055273976,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13327764509476854,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5724557185967456,[0, 9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t18678 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c18229,c18372,c18373,c18393,c18394,c18637,c18651,c18678]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18229,t18229,c18229.box),(f18372,t18372,c18372.box),(f18373,t18373,c18373.box),(f18393,t18393,c18393.box),(f18394,t18394,c18394.box),(f18637,t18637,c18637.box),(f18651,t18651,c18651.box),(f18678,t18678,c18678.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18229 : FifthStrict.CornerKernel.rawCheck f18229 t18229 c18229.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18229 : StrictCut c18229 := physical c18229 f18229 t18229 check18229
theorem check18372 : FifthStrict.CornerKernel.rawCheck f18372 t18372 c18372.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18372 : StrictCut c18372 := physical c18372 f18372 t18372 check18372
theorem check18373 : FifthStrict.CornerKernel.rawCheck f18373 t18373 c18373.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18373 : StrictCut c18373 := physical c18373 f18373 t18373 check18373
theorem check18393 : FifthStrict.CornerKernel.rawCheck f18393 t18393 c18393.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18393 : StrictCut c18393 := physical c18393 f18393 t18393 check18393
theorem check18394 : FifthStrict.CornerKernel.rawCheck f18394 t18394 c18394.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18394 : StrictCut c18394 := physical c18394 f18394 t18394 check18394
theorem check18637 : FifthStrict.CornerKernel.rawCheck f18637 t18637 c18637.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18637 : StrictCut c18637 := physical c18637 f18637 t18637 check18637
theorem check18651 : FifthStrict.CornerKernel.rawCheck f18651 t18651 c18651.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18651 : StrictCut c18651 := physical c18651 f18651 t18651 check18651
theorem check18678 : FifthStrict.CornerKernel.rawCheck f18678 t18678 c18678.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18678 : StrictCut c18678 := physical c18678 f18678 t18678 check18678
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18229
  · exact area18372
  · exact area18373
  · exact area18393
  · exact area18394
  · exact area18637
  · exact area18651
  · exact area18678
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0109
