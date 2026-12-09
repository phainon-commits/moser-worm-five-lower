import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0620
def c20650 : Cut := ⟨20650,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f20650 : AnnotatedLeaf := [⟨⟨1605519721935422,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11984616314184217,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨13557285771598432,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1097568447231548,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24836529648521654,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18976074134456661,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20650 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c20651 : Cut := ⟨20651,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f20651 : AnnotatedLeaf := [⟨⟨13765021676756999,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6197157370540900,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3678785892031890,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12033864929535951,[2, 7, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨2132245528594813,[2, 7, 10, 1, 8, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨34250518640467380,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20651 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c21081 : Cut := ⟨21081,[(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-1614540466412324,-1479995427544631)]⟩
def f21081 : AnnotatedLeaf := [⟨⟨11827452480822340,[0, 8, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17782353078943954,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5368909220786349,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12213747621581041,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17014244563598446,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7850887072195803,[0, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t21081 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c21166 : Cut := ⟨21166,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f21166 : AnnotatedLeaf := [⟨⟨24005355220405603,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7004546714950006,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7359629893064692,[0, 9, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8363476701570834,[0, 9, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18901067060003499,[0, 9, 8, 5, 10, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6423518447933300,[0, 9, 8, 5, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t21166 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c21313 : Cut := ⟨21313,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f21313 : AnnotatedLeaf := [⟨⟨7875727062093820,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18174749858761653,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7777459887318883,[0, 8, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨22690237403881339,[0, 9, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3654074821020493,[0, 9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11885345004851744,[0, 9, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t21313 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)
def c21464 : Cut := ⟨21464,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f21464 : AnnotatedLeaf := [⟨⟨13498214095370357,[9, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨6779091185341880,[9, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨5338140057040311,[2, 10, 1, 11, 5, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4054462698177052,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨22172195472446720,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20215490529551613,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t21464 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) .done .done)))
def c21488 : Cut := ⟨21488,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f21488 : AnnotatedLeaf := [⟨⟨1434291133115019,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2162383545243583,[2, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22439922220502910,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18480333288824767,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9401410282879025,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18139253567362630,[2, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t21488 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))
def c21503 : Cut := ⟨21503,[(60131020892241743,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f21503 : AnnotatedLeaf := [⟨⟨4032436493119508,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9742621797680657,[2, 7, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13225246526442195,[2, 10, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23802861275483227,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13435829008352923,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7818598936849423,[0, 9, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t21503 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)
def cuts : List Cut := [c20650,c20651,c21081,c21166,c21313,c21464,c21488,c21503]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20650,t20650,c20650.box),(f20651,t20651,c20651.box),(f21081,t21081,c21081.box),(f21166,t21166,c21166.box),(f21313,t21313,c21313.box),(f21464,t21464,c21464.box),(f21488,t21488,c21488.box),(f21503,t21503,c21503.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20650 : FifthStrict.CornerKernel.rawCheck f20650 t20650 c20650.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20650 : StrictCut c20650 := physical c20650 f20650 t20650 check20650
theorem check20651 : FifthStrict.CornerKernel.rawCheck f20651 t20651 c20651.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20651 : StrictCut c20651 := physical c20651 f20651 t20651 check20651
theorem check21081 : FifthStrict.CornerKernel.rawCheck f21081 t21081 c21081.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21081 : StrictCut c21081 := physical c21081 f21081 t21081 check21081
theorem check21166 : FifthStrict.CornerKernel.rawCheck f21166 t21166 c21166.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21166 : StrictCut c21166 := physical c21166 f21166 t21166 check21166
theorem check21313 : FifthStrict.CornerKernel.rawCheck f21313 t21313 c21313.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21313 : StrictCut c21313 := physical c21313 f21313 t21313 check21313
theorem check21464 : FifthStrict.CornerKernel.rawCheck f21464 t21464 c21464.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21464 : StrictCut c21464 := physical c21464 f21464 t21464 check21464
theorem check21488 : FifthStrict.CornerKernel.rawCheck f21488 t21488 c21488.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21488 : StrictCut c21488 := physical c21488 f21488 t21488 check21488
theorem check21503 : FifthStrict.CornerKernel.rawCheck f21503 t21503 c21503.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21503 : StrictCut c21503 := physical c21503 f21503 t21503 check21503
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20650
  · exact area20651
  · exact area21081
  · exact area21166
  · exact area21313
  · exact area21464
  · exact area21488
  · exact area21503
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0620
