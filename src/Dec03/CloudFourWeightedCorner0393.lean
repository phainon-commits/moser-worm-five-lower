import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0393
def c26669 : Cut := ⟨26669,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f26669 : AnnotatedLeaf := [⟨⟨14925828587994605,[2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18660058475183038,[2, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24200996920480536,[2, 7, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4628387311400716,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9642322742869038,[5, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t26669 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c26673 : Cut := ⟨26673,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f26673 : AnnotatedLeaf := [⟨⟨5469913220409350,[2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5029225908807982,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨40715379124173625,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1239196710466804,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19603879074070172,[2, 7, 10, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t26673 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def c26770 : Cut := ⟨26770,[(61015300611245298,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4445676850979048),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]⟩
def f26770 : AnnotatedLeaf := [⟨⟨13041795386011411,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20460963947013852,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3008767721357442,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23540777645846523,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12005289337698706,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t26770 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c26824 : Cut := ⟨26824,[(62489100142917890,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,5439393586742556),(-4843621399236970,-4305441243766195),(-5439393586742557,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26824 : AnnotatedLeaf := [⟨⟨9476553599266439,[2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7057539671045349,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3729676207533206,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29392604689510583,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22401219870572357,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26824 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c26943 : Cut := ⟨26943,[(61310060517579817,63668139768255964),(318340698841279812,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f26943 : AnnotatedLeaf := [⟨⟨31014770578754375,[0, 9, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨26371937016785747,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 11 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6202426654162517,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨2765495591335468,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5702964196889826,[2, 7, 10, 1, 3, 4, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t26943 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c26980 : Cut := ⟨26980,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f26980 : AnnotatedLeaf := [⟨⟨1853294152942554,[0, 11, 2, 8, 1, 5]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1289466249795484,[0, 11, 6, 2, 1, 5, 10]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6551198523788203,[0, 2, 9, 1, 5, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26400220054791198,[0, 11, 6, 7, 9, 1, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨35963415056610495,[0, 11, 6, 7, 1, 5, 10]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t26980 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c27047 : Cut := ⟨27047,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(-16318180760227671,-15638256561884852),(-10030814847998659,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-702476513908832)]⟩
def f27047 : AnnotatedLeaf := [⟨⟨19746336741056710,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4748272777941621,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5696827345532819,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10002520939299028,[0, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31863636234097755,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27047 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c27105 : Cut := ⟨27105,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-14278408165199213),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f27105 : AnnotatedLeaf := [⟨⟨4647910235641382,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38309974857853667,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8865338460552206,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2021171485573921,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18213198998306757,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27105 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c26669,c26673,c26770,c26824,c26943,c26980,c27047,c27105]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26669,t26669,c26669.box),(f26673,t26673,c26673.box),(f26770,t26770,c26770.box),(f26824,t26824,c26824.box),(f26943,t26943,c26943.box),(f26980,t26980,c26980.box),(f27047,t27047,c27047.box),(f27105,t27105,c27105.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26669 : FifthStrict.CornerKernel.rawCheck f26669 t26669 c26669.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26669 : StrictCut c26669 := physical c26669 f26669 t26669 check26669
theorem check26673 : FifthStrict.CornerKernel.rawCheck f26673 t26673 c26673.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26673 : StrictCut c26673 := physical c26673 f26673 t26673 check26673
theorem check26770 : FifthStrict.CornerKernel.rawCheck f26770 t26770 c26770.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26770 : StrictCut c26770 := physical c26770 f26770 t26770 check26770
theorem check26824 : FifthStrict.CornerKernel.rawCheck f26824 t26824 c26824.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26824 : StrictCut c26824 := physical c26824 f26824 t26824 check26824
theorem check26943 : FifthStrict.CornerKernel.rawCheck f26943 t26943 c26943.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26943 : StrictCut c26943 := physical c26943 f26943 t26943 check26943
theorem check26980 : FifthStrict.CornerKernel.rawCheck f26980 t26980 c26980.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26980 : StrictCut c26980 := physical c26980 f26980 t26980 check26980
theorem check27047 : FifthStrict.CornerKernel.rawCheck f27047 t27047 c27047.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27047 : StrictCut c27047 := physical c27047 f27047 t27047 check27047
theorem check27105 : FifthStrict.CornerKernel.rawCheck f27105 t27105 c27105.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27105 : StrictCut c27105 := physical c27105 f27105 t27105 check27105
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26669
  · exact area26673
  · exact area26770
  · exact area26824
  · exact area26943
  · exact area26980
  · exact area27047
  · exact area27105
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0393
