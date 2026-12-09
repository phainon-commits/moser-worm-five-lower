import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0740
def c16914 : Cut := ⟨16914,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-2719696793371279),(-8610882487532389,-351808232523256),(-5439393586742557,0),(0,2152720621883097)]⟩
def f16914 : AnnotatedLeaf := [⟨⟨4305846707541998,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26882981912783518,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23327855358471935,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8969806614669865,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8571103444460616,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t16914 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (1,3) (.branch (2,3) .done .done) .done)) .done)
def c16935 : Cut := ⟨16935,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,10611356628042660),(3399620991714097,4079545190056917),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-10763603109415486,-9687242798473938),(0,4079545190056917),(-4305441243766195,-1076360310941549)]⟩
def f16935 : AnnotatedLeaf := [⟨⟨11249679654866212,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10493483050924403,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8829313707587822,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨11609275296051931,[0, 6, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29875842328497566,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t16935 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))
def c17030 : Cut := ⟨17030,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f17030 : AnnotatedLeaf := [⟨⟨22410983048457133,[0, 5, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14342153804006228,[11, 2, 12, 1, 7]⟩,.terminal⟩,⟨⟨6760056313945689,[0, 5, 12, 3, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10573316019726826,[0, 2, 1, 7, 10]⟩,.terminal⟩,⟨⟨17971084851792058,[11, 5, 1, 7]⟩,.terminal⟩]
def t17030 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) .done .done))))
def c17077 : Cut := ⟨17077,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f17077 : AnnotatedLeaf := [⟨⟨782493733899378,[0, 9, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43336128302909466,[5, 10, 3, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2747018799245045,[0, 9, 2, 10, 3, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6288982668466440,[0, 9, 5, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18902970533407605,[0, 9, 2, 10, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17077 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,3) (.branch (2,0) .done .done) .done)) .done)
def c17228 : Cut := ⟨17228,[(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f17228 : AnnotatedLeaf := [⟨⟨6239297155937438,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨38585213970376281,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9159985709568184,[0, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6211432988726130,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11861664213319902,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t17228 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done)
def c17319 : Cut := ⟨17319,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17319 : AnnotatedLeaf := [⟨⟨19361896198520725,[0, 8, 5, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17003144180308742,[9, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨18980249997170273,[0, 2, 5, 1, 4, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2871124818435667,[0, 2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13841178843492527,[0, 8, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t17319 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done))
def c17351 : Cut := ⟨17351,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f17351 : AnnotatedLeaf := [⟨⟨16914493235573354,[0, 7, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14391566996545207,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6520861123776731,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31159721058460319,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3070951623572323,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t17351 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) .done .done))) .done)
def c17354 : Cut := ⟨17354,[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]⟩
def f17354 : AnnotatedLeaf := [⟨⟨9321577818559592,[0, 7, 8, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8252026662024252,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5732119059725542,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10611376397978780,[0, 9, 8, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨38140494099639768,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t17354 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done)))
def cuts : List Cut := [c16914,c16935,c17030,c17077,c17228,c17319,c17351,c17354]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16914,t16914,c16914.box),(f16935,t16935,c16935.box),(f17030,t17030,c17030.box),(f17077,t17077,c17077.box),(f17228,t17228,c17228.box),(f17319,t17319,c17319.box),(f17351,t17351,c17351.box),(f17354,t17354,c17354.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16914 : FifthStrict.CornerKernel.rawCheck f16914 t16914 c16914.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16914 : StrictCut c16914 := physical c16914 f16914 t16914 check16914
theorem check16935 : FifthStrict.CornerKernel.rawCheck f16935 t16935 c16935.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16935 : StrictCut c16935 := physical c16935 f16935 t16935 check16935
theorem check17030 : FifthStrict.CornerKernel.rawCheck f17030 t17030 c17030.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17030 : StrictCut c17030 := physical c17030 f17030 t17030 check17030
theorem check17077 : FifthStrict.CornerKernel.rawCheck f17077 t17077 c17077.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17077 : StrictCut c17077 := physical c17077 f17077 t17077 check17077
theorem check17228 : FifthStrict.CornerKernel.rawCheck f17228 t17228 c17228.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17228 : StrictCut c17228 := physical c17228 f17228 t17228 check17228
theorem check17319 : FifthStrict.CornerKernel.rawCheck f17319 t17319 c17319.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17319 : StrictCut c17319 := physical c17319 f17319 t17319 check17319
theorem check17351 : FifthStrict.CornerKernel.rawCheck f17351 t17351 c17351.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17351 : StrictCut c17351 := physical c17351 f17351 t17351 check17351
theorem check17354 : FifthStrict.CornerKernel.rawCheck f17354 t17354 c17354.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17354 : StrictCut c17354 := physical c17354 f17354 t17354 check17354
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16914
  · exact area16935
  · exact area17030
  · exact area17077
  · exact area17228
  · exact area17319
  · exact area17351
  · exact area17354
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0740
