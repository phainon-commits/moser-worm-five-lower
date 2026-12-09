import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0840
def c17448 : Cut := ⟨17448,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f17448 : AnnotatedLeaf := [⟨⟨21995670818180908,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6124956243900604,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9490620620207550,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨34446346355638872,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t17448 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) (.branch (2,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done))
def c17564 : Cut := ⟨17564,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f17564 : AnnotatedLeaf := [⟨⟨26884351538356379,[0, 9, 6, 2, 10, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨12077990910454551,[0, 6, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨22821880287120358,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨10273371301996647,[0, 2, 10, 3, 4]⟩,.terminal⟩]
def t17564 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)) .done)
def c17565 : Cut := ⟨17565,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f17565 : AnnotatedLeaf := [⟨⟨26884351538356379,[0, 9, 6, 2, 10, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨12077990910454551,[0, 6, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨22821880287120358,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨10273371301996647,[0, 2, 10, 3, 4]⟩,.terminal⟩]
def t17565 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)) .done)
def c17804 : Cut := ⟨17804,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6458161865649292),(-12918559768513574,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17804 : AnnotatedLeaf := [⟨⟨35856770970355867,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨16808643440177805,[0, 6, 2, 1, 11, 3, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨10617518010833820,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8774661616560442,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩]
def t17804 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done))
def c17883 : Cut := ⟨17883,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17883 : AnnotatedLeaf := [⟨⟨15305188417191421,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19094651462805706,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨413718316294511,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨37244035841636295,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t17883 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,1) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done))
def c18010 : Cut := ⟨18010,[(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18010 : AnnotatedLeaf := [⟨⟨15262210355236041,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17297359714981478,[0, 2, 10, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37267950817894369,[2, 10, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2230073149816046,[5, 10, 1, 3, 7, 12, 0, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t18010 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done))) .done)
def c18183 : Cut := ⟨18183,[(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f18183 : AnnotatedLeaf := [⟨⟨4873388900610583,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨48285509041489381,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13152428161478843,[0, 9, 7, 8, 1, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨5746267934349127,[0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18183 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (1,3) .done .done)))))
def c18228 : Cut := ⟨18228,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f18228 : AnnotatedLeaf := [⟨⟨26545805892849580,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17146084198229517,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨15082339354651986,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13283364592196851,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t18228 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (0,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)))
def cuts : List Cut := [c17448,c17564,c17565,c17804,c17883,c18010,c18183,c18228]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17448,t17448,c17448.box),(f17564,t17564,c17564.box),(f17565,t17565,c17565.box),(f17804,t17804,c17804.box),(f17883,t17883,c17883.box),(f18010,t18010,c18010.box),(f18183,t18183,c18183.box),(f18228,t18228,c18228.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17448 : FifthStrict.CornerKernel.rawCheck f17448 t17448 c17448.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17448 : StrictCut c17448 := physical c17448 f17448 t17448 check17448
theorem check17564 : FifthStrict.CornerKernel.rawCheck f17564 t17564 c17564.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17564 : StrictCut c17564 := physical c17564 f17564 t17564 check17564
theorem check17565 : FifthStrict.CornerKernel.rawCheck f17565 t17565 c17565.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17565 : StrictCut c17565 := physical c17565 f17565 t17565 check17565
theorem check17804 : FifthStrict.CornerKernel.rawCheck f17804 t17804 c17804.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17804 : StrictCut c17804 := physical c17804 f17804 t17804 check17804
theorem check17883 : FifthStrict.CornerKernel.rawCheck f17883 t17883 c17883.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17883 : StrictCut c17883 := physical c17883 f17883 t17883 check17883
theorem check18010 : FifthStrict.CornerKernel.rawCheck f18010 t18010 c18010.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18010 : StrictCut c18010 := physical c18010 f18010 t18010 check18010
theorem check18183 : FifthStrict.CornerKernel.rawCheck f18183 t18183 c18183.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18183 : StrictCut c18183 := physical c18183 f18183 t18183 check18183
theorem check18228 : FifthStrict.CornerKernel.rawCheck f18228 t18228 c18228.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18228 : StrictCut c18228 := physical c18228 f18228 t18228 check18228
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17448
  · exact area17564
  · exact area17565
  · exact area17804
  · exact area17883
  · exact area18010
  · exact area18183
  · exact area18228
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0840
