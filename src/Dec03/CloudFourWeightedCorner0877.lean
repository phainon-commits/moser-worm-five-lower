import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0877
def c28173 : Cut := ⟨28173,[(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28173 : AnnotatedLeaf := [⟨⟨8551516694314253,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨24405160031916366,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14463550313667232,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22308293699033398,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨2329073298996684,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t28173 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done))
def c28177 : Cut := ⟨28177,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28177 : AnnotatedLeaf := [⟨⟨8551516694314253,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨24405160031916366,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14463550313667232,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22308293699033398,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2329073298996684,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t28177 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)))
def c28236 : Cut := ⟨28236,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f28236 : AnnotatedLeaf := [⟨⟨24811561475989761,[2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22790246809955172,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11377578713877295,[7, 10, 1, 11, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨8053309912177060,[7, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5024897125928645,[2, 10, 3, 4, 0]⟩,.terminal⟩]
def t28236 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)) .done)
def c28359 : Cut := ⟨28359,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-16318180760227671,-5439393586742557),(-12916323731298583,-6065161188918313),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]⟩
def f28359 : AnnotatedLeaf := [⟨⟨3775771518721091,[9, 2, 1, 8, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨6081687231741254,[2, 7, 1, 12, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31062655413003308,[2, 1, 4, 9, 6]⟩,.terminal⟩,⟨⟨24422004238329102,[9, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6715475636133178,[9, 2, 1, 5, 0]⟩,.terminal⟩]
def t28359 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,2) (.branch (1,0) .done .done) .done) .done)))
def c28546 : Cut := ⟨28546,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28546 : AnnotatedLeaf := [⟨⟨8859852292432387,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16423469531619508,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8266403024992350,[2, 7, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19897332925111026,[2, 7, 10, 1, 11, 8, 5, 4, 0, 6]⟩,(.rotate 9 .terminal)⟩,⟨⟨18610536263772662,[6, 2, 7, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t28546 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (1,1) (.branch (0,0) .done .done) .done) .done)))
def c28784 : Cut := ⟨28784,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,14148475504056880),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-4305441243766195,0)]⟩
def f28784 : AnnotatedLeaf := [⟨⟨1340582395137097,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11151258709087176,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13785541891884692,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18640849236290069,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27139361805528899,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t28784 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (0,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done) .done)
def c28861 : Cut := ⟨28861,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-3229080932824647,0)]⟩
def f28861 : AnnotatedLeaf := [⟨⟨17112110034300867,[0, 6, 2, 7, 10, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨29254126422901126,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨999606651442574,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3240392750109501,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨21451358179173865,[0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t28861 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done .done))) .done) .done)
def c28990 : Cut := ⟨28990,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f28990 : AnnotatedLeaf := [⟨⟨9406473481781694,[5, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1785892560343386,[0, 5, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13249567189409095,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19919066628497037,[0, 9, 5, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27696594177896722,[0, 9, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t28990 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,0) (.branch (0,3) .done .done) .done) .done)) .done)
def cuts : List Cut := [c28173,c28177,c28236,c28359,c28546,c28784,c28861,c28990]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28173,t28173,c28173.box),(f28177,t28177,c28177.box),(f28236,t28236,c28236.box),(f28359,t28359,c28359.box),(f28546,t28546,c28546.box),(f28784,t28784,c28784.box),(f28861,t28861,c28861.box),(f28990,t28990,c28990.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28173 : FifthStrict.CornerKernel.rawCheck f28173 t28173 c28173.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28173 : StrictCut c28173 := physical c28173 f28173 t28173 check28173
theorem check28177 : FifthStrict.CornerKernel.rawCheck f28177 t28177 c28177.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28177 : StrictCut c28177 := physical c28177 f28177 t28177 check28177
theorem check28236 : FifthStrict.CornerKernel.rawCheck f28236 t28236 c28236.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28236 : StrictCut c28236 := physical c28236 f28236 t28236 check28236
theorem check28359 : FifthStrict.CornerKernel.rawCheck f28359 t28359 c28359.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28359 : StrictCut c28359 := physical c28359 f28359 t28359 check28359
theorem check28546 : FifthStrict.CornerKernel.rawCheck f28546 t28546 c28546.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28546 : StrictCut c28546 := physical c28546 f28546 t28546 check28546
theorem check28784 : FifthStrict.CornerKernel.rawCheck f28784 t28784 c28784.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28784 : StrictCut c28784 := physical c28784 f28784 t28784 check28784
theorem check28861 : FifthStrict.CornerKernel.rawCheck f28861 t28861 c28861.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28861 : StrictCut c28861 := physical c28861 f28861 t28861 check28861
theorem check28990 : FifthStrict.CornerKernel.rawCheck f28990 t28990 c28990.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28990 : StrictCut c28990 := physical c28990 f28990 t28990 check28990
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28173
  · exact area28177
  · exact area28236
  · exact area28359
  · exact area28546
  · exact area28784
  · exact area28861
  · exact area28990
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0877
