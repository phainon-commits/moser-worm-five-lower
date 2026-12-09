import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0553
def c29964 : Cut := ⟨29964,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f29964 : AnnotatedLeaf := [⟨⟨54372948228470891,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4720227957593787,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨9228583025882816,[4, 0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3735834825980440,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t29964 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c30031 : Cut := ⟨30031,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,10611356628042660),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-8159090380113836,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f30031 : AnnotatedLeaf := [⟨⟨17562760749429859,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1665598531992559,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18397263492977993,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨34431971263527523,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t30031 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c30045 : Cut := ⟨30045,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30045 : AnnotatedLeaf := [⟨⟨34767633732359849,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13041955340828220,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23682897895748541,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨565107068991324,[0, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30045 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)
def c30047 : Cut := ⟨30047,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f30047 : AnnotatedLeaf := [⟨⟨9319043048574120,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3683278106559402,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18978843360877059,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40076429521917353,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t30047 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done))
def c30224 : Cut := ⟨30224,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f30224 : AnnotatedLeaf := [⟨⟨13034792252562053,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨574778495713014,[0, 9, 2, 7, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19490935785002342,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38957087504650526,[0, 9, 6, 2, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30224 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)
def c30270 : Cut := ⟨30270,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30270 : AnnotatedLeaf := [⟨⟨14260238442791620,[2, 7, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨1221435019161048,[0, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24420195569503356,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨32155725006471910,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30270 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))
def c30394 : Cut := ⟨30394,[(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,538180155470774)]⟩
def f30394 : AnnotatedLeaf := [⟨⟨14935619341526914,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36259668541455172,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18632845132161080,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2229461022784767,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t30394 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done))
def c30422 : Cut := ⟨30422,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(16318180760227669,16658142859399078),(-10763603109415486,-9687242798473938),(5439393586742556,6799241983428195),(-3229080932824647,-1076360310941549)]⟩
def f30422 : AnnotatedLeaf := [⟨⟨15327411483618100,[0, 9, 6, 2, 7, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18790370833738518,[0, 6, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨22001601374348942,[0, 2, 7, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15938210346222374,[0, 9, 2, 7, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩]
def t30422 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)
def cuts : List Cut := [c29964,c30031,c30045,c30047,c30224,c30270,c30394,c30422]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29964,t29964,c29964.box),(f30031,t30031,c30031.box),(f30045,t30045,c30045.box),(f30047,t30047,c30047.box),(f30224,t30224,c30224.box),(f30270,t30270,c30270.box),(f30394,t30394,c30394.box),(f30422,t30422,c30422.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29964 : FifthStrict.CornerKernel.rawCheck f29964 t29964 c29964.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29964 : StrictCut c29964 := physical c29964 f29964 t29964 check29964
theorem check30031 : FifthStrict.CornerKernel.rawCheck f30031 t30031 c30031.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30031 : StrictCut c30031 := physical c30031 f30031 t30031 check30031
theorem check30045 : FifthStrict.CornerKernel.rawCheck f30045 t30045 c30045.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30045 : StrictCut c30045 := physical c30045 f30045 t30045 check30045
theorem check30047 : FifthStrict.CornerKernel.rawCheck f30047 t30047 c30047.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30047 : StrictCut c30047 := physical c30047 f30047 t30047 check30047
theorem check30224 : FifthStrict.CornerKernel.rawCheck f30224 t30224 c30224.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30224 : StrictCut c30224 := physical c30224 f30224 t30224 check30224
theorem check30270 : FifthStrict.CornerKernel.rawCheck f30270 t30270 c30270.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30270 : StrictCut c30270 := physical c30270 f30270 t30270 check30270
theorem check30394 : FifthStrict.CornerKernel.rawCheck f30394 t30394 c30394.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30394 : StrictCut c30394 := physical c30394 f30394 t30394 check30394
theorem check30422 : FifthStrict.CornerKernel.rawCheck f30422 t30422 c30422.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30422 : StrictCut c30422 := physical c30422 f30422 t30422 check30422
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29964
  · exact area30031
  · exact area30045
  · exact area30047
  · exact area30224
  · exact area30270
  · exact area30394
  · exact area30422
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0553
