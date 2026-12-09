import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0866
def c16258 : Cut := ⟨16258,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f16258 : AnnotatedLeaf := [⟨⟨9792338501355540,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12996768600112974,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2256909199248786,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨19209828282811451,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27801749454399183,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t16258 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (0,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done) .done)
def c16387 : Cut := ⟨16387,[(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(0,10611356628042660),(12238635570170752,13598483966856391),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16387 : AnnotatedLeaf := [⟨⟨4708451008539416,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20407087853045980,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15341256037948383,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13374960085171640,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18225839053222514,[0, 9, 6, 2, 7, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t16387 : CornerProof.Search := (.branch (0,3) (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done) .done)
def c16584 : Cut := ⟨16584,[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,2690900777353871),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16584 : AnnotatedLeaf := [⟨⟨7680024041006361,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28712933827654002,[0, 7, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9498176209739776,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20015278648632418,[0, 2, 10, 1, 11, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6151181310895376,[9, 2, 10, 1, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t16584 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done))
def c16925 : Cut := ⟨16925,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16925 : AnnotatedLeaf := [⟨⟨17643730642871180,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7496873164569933,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7673053621704696,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25147800991991216,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14096135616790909,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16925 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (2,1) (.branch (1,3) .done .done) .done))))
def c16953 : Cut := ⟨16953,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16953 : AnnotatedLeaf := [⟨⟨10508761062315572,[4, 0, 5, 1, 11]⟩,.terminal⟩,⟨⟨26255951410295992,[2, 1, 7, 4, 12, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22470246384387325,[5, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3942279980956572,[5, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨8880355199972472,[5, 10, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t16953 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done) .done)
def c17029 : Cut := ⟨17029,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-10225422953944712),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f17029 : AnnotatedLeaf := [⟨⟨22410983048457133,[0, 5, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14342153804006228,[11, 2, 12, 1, 7]⟩,.terminal⟩,⟨⟨6760056313945689,[0, 5, 12, 3, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10573316019726826,[0, 2, 1, 7, 10]⟩,.terminal⟩,⟨⟨17971084851792058,[11, 5, 1, 7]⟩,.terminal⟩]
def t17029 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (2,0) .done .done)))))
def c17087 : Cut := ⟨17087,[(63668139768255964,66026219018932111),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f17087 : AnnotatedLeaf := [⟨⟨7645398493573692,[0, 9, 8, 5, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨34620937548090782,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨873388119767542,[0, 9, 8, 5, 10, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18237952799471419,[0, 9, 8, 5, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10679917077024498,[0, 9, 8, 5, 3, 7]⟩,(.rotate 4 .terminal)⟩]
def t17087 : CornerProof.Search := (.branch (1,1) .done (.branch (0,0) (.branch (0,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done))
def c17250 : Cut := ⟨17250,[(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17250 : AnnotatedLeaf := [⟨⟨12005979217104025,[9, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24572942944694384,[0, 8, 3, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1223251445770121,[4, 0, 8, 1, 11]⟩,.terminal⟩,⟨⟨32617939348021197,[9, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨1637481082338207,[0, 8, 1, 4, 7]⟩,.terminal⟩]
def t17250 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done))
def cuts : List Cut := [c16258,c16387,c16584,c16925,c16953,c17029,c17087,c17250]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16258,t16258,c16258.box),(f16387,t16387,c16387.box),(f16584,t16584,c16584.box),(f16925,t16925,c16925.box),(f16953,t16953,c16953.box),(f17029,t17029,c17029.box),(f17087,t17087,c17087.box),(f17250,t17250,c17250.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16258 : FifthStrict.CornerKernel.rawCheck f16258 t16258 c16258.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16258 : StrictCut c16258 := physical c16258 f16258 t16258 check16258
theorem check16387 : FifthStrict.CornerKernel.rawCheck f16387 t16387 c16387.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16387 : StrictCut c16387 := physical c16387 f16387 t16387 check16387
theorem check16584 : FifthStrict.CornerKernel.rawCheck f16584 t16584 c16584.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16584 : StrictCut c16584 := physical c16584 f16584 t16584 check16584
theorem check16925 : FifthStrict.CornerKernel.rawCheck f16925 t16925 c16925.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16925 : StrictCut c16925 := physical c16925 f16925 t16925 check16925
theorem check16953 : FifthStrict.CornerKernel.rawCheck f16953 t16953 c16953.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16953 : StrictCut c16953 := physical c16953 f16953 t16953 check16953
theorem check17029 : FifthStrict.CornerKernel.rawCheck f17029 t17029 c17029.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17029 : StrictCut c17029 := physical c17029 f17029 t17029 check17029
theorem check17087 : FifthStrict.CornerKernel.rawCheck f17087 t17087 c17087.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17087 : StrictCut c17087 := physical c17087 f17087 t17087 check17087
theorem check17250 : FifthStrict.CornerKernel.rawCheck f17250 t17250 c17250.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17250 : StrictCut c17250 := physical c17250 f17250 t17250 check17250
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16258
  · exact area16387
  · exact area16584
  · exact area16925
  · exact area16953
  · exact area17029
  · exact area17087
  · exact area17250
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0866
