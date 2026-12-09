import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0715
def c27240 : Cut := ⟨27240,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f27240 : AnnotatedLeaf := [⟨⟨5215131763237263,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28217570078387783,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19297068719353374,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19327823476949514,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal)))⟩]
def t27240 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)
def c27245 : Cut := ⟨27245,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27245 : AnnotatedLeaf := [⟨⟨2438664826748767,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28540399052431993,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7287758495849758,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33790771662897416,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t27245 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done (.branch (1,1) .done .done))) .done)
def c27344 : Cut := ⟨27344,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(1768559438007110,8842797190035550),(0,679924198342819),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f27344 : AnnotatedLeaf := [⟨⟨29683985711904009,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8711306274039286,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9356197529327145,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24306104522657494,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t27344 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done)
def c27376 : Cut := ⟨27376,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27376 : AnnotatedLeaf := [⟨⟨40420928272522330,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12385413262702925,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8383995686317882,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10867256816384796,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27376 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)
def c27377 : Cut := ⟨27377,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27377 : AnnotatedLeaf := [⟨⟨10703445899090515,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19235843903715138,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17227930871329008,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24890373363793273,[0, 9, 6, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t27377 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done .done)) .done) .done)
def c27379 : Cut := ⟨27379,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27379 : AnnotatedLeaf := [⟨⟨2871945554431759,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16456409851676943,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23518864859441996,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29210373772377237,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t27379 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (1,1) (.branch (0,0) .done .done) .done) .done) .done)
def c27399 : Cut := ⟨27399,[(68384298269608258,70742377520284405),(341331971535372243,342216251254375798),(0,10611356628042660),(1359848396685639,2039772595028458),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-3229080932824647,-192552302788151)]⟩
def f27399 : AnnotatedLeaf := [⟨⟨18477212258254202,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13911343772765455,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18336015114506506,[2, 10, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨21333022892401771,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t27399 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done)
def c27420 : Cut := ⟨27420,[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-2152720621883098,0)]⟩
def f27420 : AnnotatedLeaf := [⟨⟨18305937410063947,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨30733668139804895,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨16487686450369106,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨6530302037689986,[0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 5 .terminal)⟩]
def t27420 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done) .done)
def cuts : List Cut := [c27240,c27245,c27344,c27376,c27377,c27379,c27399,c27420]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27240,t27240,c27240.box),(f27245,t27245,c27245.box),(f27344,t27344,c27344.box),(f27376,t27376,c27376.box),(f27377,t27377,c27377.box),(f27379,t27379,c27379.box),(f27399,t27399,c27399.box),(f27420,t27420,c27420.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27240 : FifthStrict.CornerKernel.rawCheck f27240 t27240 c27240.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27240 : StrictCut c27240 := physical c27240 f27240 t27240 check27240
theorem check27245 : FifthStrict.CornerKernel.rawCheck f27245 t27245 c27245.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27245 : StrictCut c27245 := physical c27245 f27245 t27245 check27245
theorem check27344 : FifthStrict.CornerKernel.rawCheck f27344 t27344 c27344.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27344 : StrictCut c27344 := physical c27344 f27344 t27344 check27344
theorem check27376 : FifthStrict.CornerKernel.rawCheck f27376 t27376 c27376.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27376 : StrictCut c27376 := physical c27376 f27376 t27376 check27376
theorem check27377 : FifthStrict.CornerKernel.rawCheck f27377 t27377 c27377.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27377 : StrictCut c27377 := physical c27377 f27377 t27377 check27377
theorem check27379 : FifthStrict.CornerKernel.rawCheck f27379 t27379 c27379.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27379 : StrictCut c27379 := physical c27379 f27379 t27379 check27379
theorem check27399 : FifthStrict.CornerKernel.rawCheck f27399 t27399 c27399.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27399 : StrictCut c27399 := physical c27399 f27399 t27399 check27399
theorem check27420 : FifthStrict.CornerKernel.rawCheck f27420 t27420 c27420.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27420 : StrictCut c27420 := physical c27420 f27420 t27420 check27420
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27240
  · exact area27245
  · exact area27344
  · exact area27376
  · exact area27377
  · exact area27379
  · exact area27399
  · exact area27420
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0715
