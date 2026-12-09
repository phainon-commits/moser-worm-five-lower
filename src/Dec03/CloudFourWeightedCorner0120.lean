import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0120
def c27248 : Cut := ⟨27248,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27248 : AnnotatedLeaf := [⟨⟨2438664826748767,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28540399052431993,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7287758495849758,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33790771662897416,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27248 : CornerProof.Search := (.branch (1,3) .done .done)
def c27286 : Cut := ⟨27286,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-4993550914575744),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f27286 : AnnotatedLeaf := [⟨⟨5349911745890317,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨584069385715482,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14773081188383381,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨51350531717938754,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t27286 : CornerProof.Search := (.branch (1,3) .done .done)
def c27369 : Cut := ⟨27369,[(11790396253380733,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]⟩
def f27369 : AnnotatedLeaf := [⟨⟨6834875299177157,[0, 9, 2, 3, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨38913541986565444,[0, 9, 6, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10192580914214655,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16116595837970678,[0, 9, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27369 : CornerProof.Search := (.branch (1,3) .done .done)
def c27373 : Cut := ⟨27373,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-4305441243766195),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f27373 : AnnotatedLeaf := [⟨⟨16341902696645708,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨13014032387662132,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4552308831557878,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38149350122062217,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27373 : CornerProof.Search := (.branch (2,0) .done .done)
def c27392 : Cut := ⟨27392,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,8842797190035550),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]⟩
def f27392 : AnnotatedLeaf := [⟨⟨229188833555230,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18244211361801583,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨23578472630612426,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30005721211958694,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 8 .terminal)⟩]
def t27392 : CornerProof.Search := (.branch (2,3) .done .done)
def c27425 : Cut := ⟨27425,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f27425 : AnnotatedLeaf := [⟨⟨6248449335071383,[0, 9, 6, 2, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨14239972446380996,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35233757265309052,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16335414991166503,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27425 : CornerProof.Search := (.branch (1,3) .done .done)
def c27448 : Cut := ⟨27448,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27448 : AnnotatedLeaf := [⟨⟨10289849576716428,[4, 0, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨4010722297444149,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25307954903463222,[5, 6, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32449067260304136,[4, 9, 5, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t27448 : CornerProof.Search := (.branch (1,0) .done .done)
def c27453 : Cut := ⟨27453,[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-14332918384009016,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f27453 : AnnotatedLeaf := [⟨⟨9623184390007753,[4, 9, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨12395195645168913,[4, 9, 2, 10, 1, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨8619709470744440,[5, 6, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41419504532006828,[5, 6, 10, 1, 11, 7, 4, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t27453 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c27248,c27286,c27369,c27373,c27392,c27425,c27448,c27453]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27248,t27248,c27248.box),(f27286,t27286,c27286.box),(f27369,t27369,c27369.box),(f27373,t27373,c27373.box),(f27392,t27392,c27392.box),(f27425,t27425,c27425.box),(f27448,t27448,c27448.box),(f27453,t27453,c27453.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27248 : FifthStrict.CornerKernel.rawCheck f27248 t27248 c27248.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27248 : StrictCut c27248 := physical c27248 f27248 t27248 check27248
theorem check27286 : FifthStrict.CornerKernel.rawCheck f27286 t27286 c27286.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27286 : StrictCut c27286 := physical c27286 f27286 t27286 check27286
theorem check27369 : FifthStrict.CornerKernel.rawCheck f27369 t27369 c27369.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27369 : StrictCut c27369 := physical c27369 f27369 t27369 check27369
theorem check27373 : FifthStrict.CornerKernel.rawCheck f27373 t27373 c27373.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27373 : StrictCut c27373 := physical c27373 f27373 t27373 check27373
theorem check27392 : FifthStrict.CornerKernel.rawCheck f27392 t27392 c27392.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27392 : StrictCut c27392 := physical c27392 f27392 t27392 check27392
theorem check27425 : FifthStrict.CornerKernel.rawCheck f27425 t27425 c27425.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27425 : StrictCut c27425 := physical c27425 f27425 t27425 check27425
theorem check27448 : FifthStrict.CornerKernel.rawCheck f27448 t27448 c27448.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27448 : StrictCut c27448 := physical c27448 f27448 t27448 check27448
theorem check27453 : FifthStrict.CornerKernel.rawCheck f27453 t27453 c27453.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27453 : StrictCut c27453 := physical c27453 f27453 t27453 check27453
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27248
  · exact area27286
  · exact area27369
  · exact area27373
  · exact area27392
  · exact area27425
  · exact area27448
  · exact area27453
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0120
