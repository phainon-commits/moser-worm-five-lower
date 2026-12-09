import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0331
def c27265 : Cut := ⟨27265,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27265 : AnnotatedLeaf := [⟨⟨38091517850008881,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10649919500626509,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23316156687292545,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t27265 : CornerProof.Search := .done
def c27278 : Cut := ⟨27278,[(0,9432317002704587),(431528502873734856,435065621749749076),(0,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]⟩
def f27278 : AnnotatedLeaf := [⟨⟨14577825212609333,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39889730745723279,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17590038079595323,[8, 9, 6, 1, 11]⟩,.terminal⟩]
def t27278 : CornerProof.Search := .done
def c27293 : Cut := ⟨27293,[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f27293 : AnnotatedLeaf := [⟨⟨349908793994507,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38362685021587320,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33345000222346107,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t27293 : CornerProof.Search := .done
def c27302 : Cut := ⟨27302,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,4305441243766194)]⟩
def f27302 : AnnotatedLeaf := [⟨⟨36718993296862675,[2, 10, 11, 8, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26674072824588043,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8664527916477217,[4, 0, 6, 2, 1, 11]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t27302 : CornerProof.Search := .done
def c27305 : Cut := ⟨27305,[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,4305441243766194)]⟩
def f27305 : AnnotatedLeaf := [⟨⟨36718993296862675,[2, 10, 11, 8, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26674072824588043,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8664527916477217,[4, 0, 6, 2, 1, 11]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t27305 : CornerProof.Search := .done
def c27310 : Cut := ⟨27310,[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,0)]⟩
def f27310 : AnnotatedLeaf := [⟨⟨19959506935538191,[0, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27119424162695183,[4, 5, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24978662939694561,[4, 6, 7, 10, 1, 11]⟩,.terminal⟩]
def t27310 : CornerProof.Search := .done
def c27311 : Cut := ⟨27311,[(68384298269608258,70742377520284405),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-5439393586742557,-1359848396685640),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27311 : AnnotatedLeaf := [⟨⟨9379318361295719,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨18489025956681532,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨44189249719950683,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27311 : CornerProof.Search := .done
def c27320 : Cut := ⟨27320,[(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(3537118876014220,10611356628042660),(-5439393586742557,-1359848396685640),(-10225422953944712,-9687242798473938),(-8159090380113836,-5439393586742557),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27320 : AnnotatedLeaf := [⟨⟨13485329247322324,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28051522764420674,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30520742026184937,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t27320 : CornerProof.Search := .done
def c27321 : Cut := ⟨27321,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27321 : AnnotatedLeaf := [⟨⟨15459482157465510,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35086997707647192,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21511114172815232,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27321 : CornerProof.Search := .done
def c27324 : Cut := ⟨27324,[(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f27324 : AnnotatedLeaf := [⟨⟨51156337510812855,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4752671745194176,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16148584781920904,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t27324 : CornerProof.Search := .done
def c27329 : Cut := ⟨27329,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27329 : AnnotatedLeaf := [⟨⟨15334508997188236,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨42168467129211785,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14554617911527914,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t27329 : CornerProof.Search := .done
def c27330 : Cut := ⟨27330,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27330 : AnnotatedLeaf := [⟨⟨12383482238529002,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26078979059925416,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33595132739473517,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t27330 : CornerProof.Search := .done
def c27339 : Cut := ⟨27339,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27339 : AnnotatedLeaf := [⟨⟨10258737331137529,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨46303640267187981,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15495216439602425,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27339 : CornerProof.Search := .done
def c27340 : Cut := ⟨27340,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27340 : AnnotatedLeaf := [⟨⟨9723884075318339,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15575754707974920,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨46757955254634675,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27340 : CornerProof.Search := .done
def c27342 : Cut := ⟨27342,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(3399620991714097,4079545190056917),(-8610882487532389,-7534522176590841),(-2039772595028460,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f27342 : AnnotatedLeaf := [⟨⟨46668617719843655,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨559386561280948,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24829589756803331,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t27342 : CornerProof.Search := .done
def c27352 : Cut := ⟨27352,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f27352 : AnnotatedLeaf := [⟨⟨21459025611582659,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15669060949148883,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34929507477196392,[0, 6, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t27352 : CornerProof.Search := .done
def c27360 : Cut := ⟨27360,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,7074237752028440),(1359848396685639,2039772595028458),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27360 : AnnotatedLeaf := [⟨⟨28582689005854507,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9319935553933874,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨34154969478139553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27360 : CornerProof.Search := .done
def c27382 : Cut := ⟨27382,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27382 : AnnotatedLeaf := [⟨⟨26208462573473748,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15388424017645312,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30460707446808874,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t27382 : CornerProof.Search := .done
def cuts : List Cut := [c27265,c27278,c27293,c27302,c27305,c27310,c27311,c27320,c27321,c27324,c27329,c27330,c27339,c27340,c27342,c27352,c27360,c27382]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27265,t27265,c27265.box),(f27278,t27278,c27278.box),(f27293,t27293,c27293.box),(f27302,t27302,c27302.box),(f27305,t27305,c27305.box),(f27310,t27310,c27310.box),(f27311,t27311,c27311.box),(f27320,t27320,c27320.box),(f27321,t27321,c27321.box),(f27324,t27324,c27324.box),(f27329,t27329,c27329.box),(f27330,t27330,c27330.box),(f27339,t27339,c27339.box),(f27340,t27340,c27340.box),(f27342,t27342,c27342.box),(f27352,t27352,c27352.box),(f27360,t27360,c27360.box),(f27382,t27382,c27382.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27265 : FifthStrict.CornerKernel.rawCheck f27265 t27265 c27265.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27265 : StrictCut c27265 := physical c27265 f27265 t27265 check27265
theorem check27278 : FifthStrict.CornerKernel.rawCheck f27278 t27278 c27278.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27278 : StrictCut c27278 := physical c27278 f27278 t27278 check27278
theorem check27293 : FifthStrict.CornerKernel.rawCheck f27293 t27293 c27293.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27293 : StrictCut c27293 := physical c27293 f27293 t27293 check27293
theorem check27302 : FifthStrict.CornerKernel.rawCheck f27302 t27302 c27302.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27302 : StrictCut c27302 := physical c27302 f27302 t27302 check27302
theorem check27305 : FifthStrict.CornerKernel.rawCheck f27305 t27305 c27305.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27305 : StrictCut c27305 := physical c27305 f27305 t27305 check27305
theorem check27310 : FifthStrict.CornerKernel.rawCheck f27310 t27310 c27310.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27310 : StrictCut c27310 := physical c27310 f27310 t27310 check27310
theorem check27311 : FifthStrict.CornerKernel.rawCheck f27311 t27311 c27311.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27311 : StrictCut c27311 := physical c27311 f27311 t27311 check27311
theorem check27320 : FifthStrict.CornerKernel.rawCheck f27320 t27320 c27320.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27320 : StrictCut c27320 := physical c27320 f27320 t27320 check27320
theorem check27321 : FifthStrict.CornerKernel.rawCheck f27321 t27321 c27321.box = true := check_of_batch batchCheckOK 8 rfl
theorem area27321 : StrictCut c27321 := physical c27321 f27321 t27321 check27321
theorem check27324 : FifthStrict.CornerKernel.rawCheck f27324 t27324 c27324.box = true := check_of_batch batchCheckOK 9 rfl
theorem area27324 : StrictCut c27324 := physical c27324 f27324 t27324 check27324
theorem check27329 : FifthStrict.CornerKernel.rawCheck f27329 t27329 c27329.box = true := check_of_batch batchCheckOK 10 rfl
theorem area27329 : StrictCut c27329 := physical c27329 f27329 t27329 check27329
theorem check27330 : FifthStrict.CornerKernel.rawCheck f27330 t27330 c27330.box = true := check_of_batch batchCheckOK 11 rfl
theorem area27330 : StrictCut c27330 := physical c27330 f27330 t27330 check27330
theorem check27339 : FifthStrict.CornerKernel.rawCheck f27339 t27339 c27339.box = true := check_of_batch batchCheckOK 12 rfl
theorem area27339 : StrictCut c27339 := physical c27339 f27339 t27339 check27339
theorem check27340 : FifthStrict.CornerKernel.rawCheck f27340 t27340 c27340.box = true := check_of_batch batchCheckOK 13 rfl
theorem area27340 : StrictCut c27340 := physical c27340 f27340 t27340 check27340
theorem check27342 : FifthStrict.CornerKernel.rawCheck f27342 t27342 c27342.box = true := check_of_batch batchCheckOK 14 rfl
theorem area27342 : StrictCut c27342 := physical c27342 f27342 t27342 check27342
theorem check27352 : FifthStrict.CornerKernel.rawCheck f27352 t27352 c27352.box = true := check_of_batch batchCheckOK 15 rfl
theorem area27352 : StrictCut c27352 := physical c27352 f27352 t27352 check27352
theorem check27360 : FifthStrict.CornerKernel.rawCheck f27360 t27360 c27360.box = true := check_of_batch batchCheckOK 16 rfl
theorem area27360 : StrictCut c27360 := physical c27360 f27360 t27360 check27360
theorem check27382 : FifthStrict.CornerKernel.rawCheck f27382 t27382 c27382.box = true := check_of_batch batchCheckOK 17 rfl
theorem area27382 : StrictCut c27382 := physical c27382 f27382 t27382 check27382
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27265
  · exact area27278
  · exact area27293
  · exact area27302
  · exact area27305
  · exact area27310
  · exact area27311
  · exact area27320
  · exact area27321
  · exact area27324
  · exact area27329
  · exact area27330
  · exact area27339
  · exact area27340
  · exact area27342
  · exact area27352
  · exact area27360
  · exact area27382
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0331
