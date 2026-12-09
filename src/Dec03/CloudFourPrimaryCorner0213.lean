import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0213
def c2197 : Cut := ⟨2197,[(73100456770960552,75458536021636699),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11032693187150874,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f2197 : AnnotatedLeaf := [⟨⟨35523528439003136,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18819183425772800,[6, 2, 7, 10, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14083326226907136,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3631555946244864,[6, 2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2197 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))) .done))
def c2655 : Cut := ⟨2655,[(61310060517579817,63668139768255964),(313919300246262037,314803579965265592),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f2655 : AnnotatedLeaf := [⟨⟨3864295345975808,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨14429466864418816,[1, 5, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5975569595247104,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨47788262232286208,[1, 5, 12, 0, 9, 6, 7]⟩,.terminal⟩]
def t2655 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,0) .done (.branch (2,3) .done .done))) .done)))
def c3213 : Cut := ⟨3213,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3213 : AnnotatedLeaf := [⟨⟨47354450618613760,[5, 0, 6, 2, 7, 1, 8]⟩,.terminal⟩,⟨⟨18072169665289728,[4, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨2758878084432640,[2, 7, 1, 11, 5, 0]⟩,.terminal⟩,⟨⟨3872095669591808,[7, 11, 5, 0, 9, 2]⟩,.terminal⟩]
def t3213 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done) .done) .done)
def c4090 : Cut := ⟨4090,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4090 : AnnotatedLeaf := [⟨⟨37622167936719360,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨15874250715144192,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨12364755900799744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨6196419485264640,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩]
def t4090 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done) .done))
def c4144 : Cut := ⟨4144,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4144 : AnnotatedLeaf := [⟨⟨29165308636227840,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨16644343850691840,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14302114311490304,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨11945827239517952,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t4144 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,1) (.branch (0,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done)) .done) .done) .done)
def c5475 : Cut := ⟨5475,[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f5475 : AnnotatedLeaf := [⟨⟨12061787335001856,[6, 4, 7, 12, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨49165810948238336,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨7823377429340672,[6, 4, 12, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨3006618325347072,[6, 4, 7, 0, 9, 2, 3, 1]⟩,.terminal⟩]
def t5475 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done (.branch (1,0) (.branch (2,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done) .done)))
def c5792 : Cut := ⟨5792,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9086368933310463),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5792 : AnnotatedLeaf := [⟨⟨636039585190912,[2, 1, 11, 5, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨66309924354845696,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨4934723477338880,[2, 1, 5, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨176906620552448,[2, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩]
def t5792 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))))
def c5878 : Cut := ⟨5878,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5878 : AnnotatedLeaf := [⟨⟨38974322223396608,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨22484006553062400,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨7889029704633088,[6, 2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨2710235556835840,[6, 2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩]
def t5878 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,3) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,1) .done .done)) .done)) .done) .done)
def cuts : List Cut := [c2197,c2655,c3213,c4090,c4144,c5475,c5792,c5878]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2197,t2197,c2197.box),(f2655,t2655,c2655.box),(f3213,t3213,c3213.box),(f4090,t4090,c4090.box),(f4144,t4144,c4144.box),(f5475,t5475,c5475.box),(f5792,t5792,c5792.box),(f5878,t5878,c5878.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2197 : FifthStrict.CornerKernel.rawCheck f2197 t2197 c2197.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2197 : StrictCut c2197 := physical c2197 f2197 t2197 check2197
theorem check2655 : FifthStrict.CornerKernel.rawCheck f2655 t2655 c2655.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2655 : StrictCut c2655 := physical c2655 f2655 t2655 check2655
theorem check3213 : FifthStrict.CornerKernel.rawCheck f3213 t3213 c3213.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3213 : StrictCut c3213 := physical c3213 f3213 t3213 check3213
theorem check4090 : FifthStrict.CornerKernel.rawCheck f4090 t4090 c4090.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4090 : StrictCut c4090 := physical c4090 f4090 t4090 check4090
theorem check4144 : FifthStrict.CornerKernel.rawCheck f4144 t4144 c4144.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4144 : StrictCut c4144 := physical c4144 f4144 t4144 check4144
theorem check5475 : FifthStrict.CornerKernel.rawCheck f5475 t5475 c5475.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5475 : StrictCut c5475 := physical c5475 f5475 t5475 check5475
theorem check5792 : FifthStrict.CornerKernel.rawCheck f5792 t5792 c5792.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5792 : StrictCut c5792 := physical c5792 f5792 t5792 check5792
theorem check5878 : FifthStrict.CornerKernel.rawCheck f5878 t5878 c5878.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5878 : StrictCut c5878 := physical c5878 f5878 t5878 check5878
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2197
  · exact area2655
  · exact area3213
  · exact area4090
  · exact area4144
  · exact area5475
  · exact area5792
  · exact area5878
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0213
