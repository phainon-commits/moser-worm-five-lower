import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0208
def c18468 : Cut := ⟨18468,[(60720540704910780,61015300611245298),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f18468 : AnnotatedLeaf := [⟨⟨49135303911847680,[2, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨22922290126080256,[2, 1, 11, 4, 5, 12, 0]⟩,.terminal⟩]
def t18468 : CornerProof.Search := (.branch (2,1) (.branch (1,1) (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done (.branch (2,3) .done .done))) .done) .done) .done)
def c18608 : Cut := ⟨18608,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-84302340992793),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18608 : AnnotatedLeaf := [⟨⟨68961951597936128,[2, 1, 9, 10, 11, 0]⟩,.terminal⟩,⟨⟨3095642439991808,[1, 10, 11, 0, 6, 2]⟩,.terminal⟩]
def t18608 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) (.branch (0,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done)) .done)
def c19038 : Cut := ⟨19038,[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-3961664550674406,-2152720621883098)]⟩
def f19038 : AnnotatedLeaf := [⟨⟨40781981106319360,[0, 9, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨31275612931608576,[0, 8, 5, 1, 7]⟩,.terminal⟩]
def t19038 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) (.branch (1,1) .done (.branch (0,3) .done .done)) .done))) .done)
def c21421 : Cut := ⟨21421,[(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]⟩
def f21421 : AnnotatedLeaf := [⟨⟨26593603177232384,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨45463990860695552,[11, 4, 12, 0, 2, 3, 1]⟩,.terminal⟩]
def t21421 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done)) .done)
def c21983 : Cut := ⟨21983,[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]⟩
def f21983 : AnnotatedLeaf := [⟨⟨41598857958597376,[11, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨30458736079330560,[11, 2, 3, 1, 10]⟩,.terminal⟩]
def t21983 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done) .done)))
def c27346 : Cut := ⟨27346,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f27346 : AnnotatedLeaf := [⟨⟨63253917924211200,[6, 2, 7, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨8803676113716736,[0, 6, 2, 10, 11, 12]⟩,.terminal⟩]
def t27346 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,3) .done (.branch (1,3) (.branch (2,3) .done (.branch (1,1) .done .done)) .done)) .done) .done)
def c28811 : Cut := ⟨28811,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28811 : AnnotatedLeaf := [⟨⟨20190949960271872,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨51866644077656064,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩]
def t28811 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,3) (.branch (2,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done)) .done)
def c29219 : Cut := ⟨29219,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4567078044262268,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f29219 : AnnotatedLeaf := [⟨⟨55051011374836736,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨17006582663091200,[12, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩]
def t29219 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done (.branch (1,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done))) .done)
def cuts : List Cut := [c18468,c18608,c19038,c21421,c21983,c27346,c28811,c29219]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18468,t18468,c18468.box),(f18608,t18608,c18608.box),(f19038,t19038,c19038.box),(f21421,t21421,c21421.box),(f21983,t21983,c21983.box),(f27346,t27346,c27346.box),(f28811,t28811,c28811.box),(f29219,t29219,c29219.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18468 : FifthStrict.CornerKernel.rawCheck f18468 t18468 c18468.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18468 : StrictCut c18468 := physical c18468 f18468 t18468 check18468
theorem check18608 : FifthStrict.CornerKernel.rawCheck f18608 t18608 c18608.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18608 : StrictCut c18608 := physical c18608 f18608 t18608 check18608
theorem check19038 : FifthStrict.CornerKernel.rawCheck f19038 t19038 c19038.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19038 : StrictCut c19038 := physical c19038 f19038 t19038 check19038
theorem check21421 : FifthStrict.CornerKernel.rawCheck f21421 t21421 c21421.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21421 : StrictCut c21421 := physical c21421 f21421 t21421 check21421
theorem check21983 : FifthStrict.CornerKernel.rawCheck f21983 t21983 c21983.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21983 : StrictCut c21983 := physical c21983 f21983 t21983 check21983
theorem check27346 : FifthStrict.CornerKernel.rawCheck f27346 t27346 c27346.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27346 : StrictCut c27346 := physical c27346 f27346 t27346 check27346
theorem check28811 : FifthStrict.CornerKernel.rawCheck f28811 t28811 c28811.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28811 : StrictCut c28811 := physical c28811 f28811 t28811 check28811
theorem check29219 : FifthStrict.CornerKernel.rawCheck f29219 t29219 c29219.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29219 : StrictCut c29219 := physical c29219 f29219 t29219 check29219
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18468
  · exact area18608
  · exact area19038
  · exact area21421
  · exact area21983
  · exact area27346
  · exact area28811
  · exact area29219
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0208
