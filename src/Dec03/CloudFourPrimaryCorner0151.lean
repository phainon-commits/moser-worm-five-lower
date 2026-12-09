import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0151
def c4143 : Cut := ⟨4143,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4143 : AnnotatedLeaf := [⟨⟨51078471723571456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9957934106398208,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨11021188207958272,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t4143 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done)
def c4919 : Cut := ⟨4919,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-8610882487532389,-6458161865649292),(-8499052479285246,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4919 : AnnotatedLeaf := [⟨⟨32485517589587456,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17677268127385600,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨21894808320954880,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩]
def t4919 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)
def c4921 : Cut := ⟨4921,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-8610882487532389,-6458161865649292),(-8499052479285246,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4921 : AnnotatedLeaf := [⟨⟨32485517589587456,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17677268127385600,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨21894808320954880,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩]
def t4921 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)
def c6927 : Cut := ⟨6927,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6927 : AnnotatedLeaf := [⟨⟨37749198660778496,[7, 1, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨2207837334378240,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨32100558042771200,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩]
def t6927 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))
def c6932 : Cut := ⟨6932,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6932 : AnnotatedLeaf := [⟨⟨37749198660778496,[7, 1, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨2207837334378240,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨32100558042771200,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩]
def t6932 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))
def c6933 : Cut := ⟨6933,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f6933 : AnnotatedLeaf := [⟨⟨37749198660778496,[7, 1, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨2207837334378240,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨32100558042771200,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩]
def t6933 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))
def c6934 : Cut := ⟨6934,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6934 : AnnotatedLeaf := [⟨⟨37749198660778496,[7, 1, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨2207837334378240,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨32100558042771200,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩]
def t6934 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))
def c6935 : Cut := ⟨6935,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f6935 : AnnotatedLeaf := [⟨⟨37749198660778496,[7, 1, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨2207837334378240,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨32100558042771200,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩]
def t6935 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))
def cuts : List Cut := [c4143,c4919,c4921,c6927,c6932,c6933,c6934,c6935]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4143,t4143,c4143.box),(f4919,t4919,c4919.box),(f4921,t4921,c4921.box),(f6927,t6927,c6927.box),(f6932,t6932,c6932.box),(f6933,t6933,c6933.box),(f6934,t6934,c6934.box),(f6935,t6935,c6935.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4143 : FifthStrict.CornerKernel.rawCheck f4143 t4143 c4143.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4143 : StrictCut c4143 := physical c4143 f4143 t4143 check4143
theorem check4919 : FifthStrict.CornerKernel.rawCheck f4919 t4919 c4919.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4919 : StrictCut c4919 := physical c4919 f4919 t4919 check4919
theorem check4921 : FifthStrict.CornerKernel.rawCheck f4921 t4921 c4921.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4921 : StrictCut c4921 := physical c4921 f4921 t4921 check4921
theorem check6927 : FifthStrict.CornerKernel.rawCheck f6927 t6927 c6927.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6927 : StrictCut c6927 := physical c6927 f6927 t6927 check6927
theorem check6932 : FifthStrict.CornerKernel.rawCheck f6932 t6932 c6932.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6932 : StrictCut c6932 := physical c6932 f6932 t6932 check6932
theorem check6933 : FifthStrict.CornerKernel.rawCheck f6933 t6933 c6933.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6933 : StrictCut c6933 := physical c6933 f6933 t6933 check6933
theorem check6934 : FifthStrict.CornerKernel.rawCheck f6934 t6934 c6934.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6934 : StrictCut c6934 := physical c6934 f6934 t6934 check6934
theorem check6935 : FifthStrict.CornerKernel.rawCheck f6935 t6935 c6935.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6935 : StrictCut c6935 := physical c6935 f6935 t6935 check6935
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4143
  · exact area4919
  · exact area4921
  · exact area6927
  · exact area6932
  · exact area6933
  · exact area6934
  · exact area6935
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0151
