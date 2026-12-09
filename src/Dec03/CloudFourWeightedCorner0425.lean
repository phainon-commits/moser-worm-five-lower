import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0425
def c28838 : Cut := ⟨28838,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f28838 : AnnotatedLeaf := [⟨⟨639403781271493,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3938928578315588,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨15695046358710841,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16225934645952947,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨17186020949657450,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18372259724019614,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28838 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c29024 : Cut := ⟨29024,[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f29024 : AnnotatedLeaf := [⟨⟨13641267429099203,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6631652550282154,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11447810705944883,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13293135935659863,[0, 9, 5, 10, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13265043417961141,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13778683998980688,[0, 9, 8, 5, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29024 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done .done))
def c29150 : Cut := ⟨29150,[(61310060517579817,66026219018932111),(148558992792597245,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-19037877553598949,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f29150 : AnnotatedLeaf := [⟨⟨26867064804298557,[0, 9, 2, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1689514449143262,[0, 7, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5460270046289901,[0, 7, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6665557174783684,[0, 7, 2, 10, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8082491364294157,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23292696199118373,[0, 9, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29150 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c29493 : Cut := ⟨29493,[(58951981266903670,60131020892241743),(328952055469322472,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f29493 : AnnotatedLeaf := [⟨⟨13397679700456611,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5497681478962994,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6982215706269682,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13191798616268888,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3588972009786324,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29399246526183435,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t29493 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c29528 : Cut := ⟨29528,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f29528 : AnnotatedLeaf := [⟨⟨5140520669379933,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6500093483156747,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21428914637960569,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16216103340211298,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15080730236517916,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7691231670701470,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29528 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c29559 : Cut := ⟨29559,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f29559 : AnnotatedLeaf := [⟨⟨2999763548521651,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6538283352978409,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17078523485316630,[2, 7, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19589182927766136,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1094617615600532,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24757223107744575,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29559 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c29569 : Cut := ⟨29569,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2152720621883098,-1614540466412324),(-9518938776799475,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(0,538180155470774)]⟩
def f29569 : AnnotatedLeaf := [⟨⟨11402704104676831,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10907933533524732,[4, 12, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5171796686470823,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1400982222040611,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30584040617842732,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12590136873372204,[2, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t29569 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c29570 : Cut := ⟨29570,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-2719696793371279),(-6458161865649292,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]⟩
def f29570 : AnnotatedLeaf := [⟨⟨18516931034089323,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1994773472233729,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8350926350008728,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33553814915093487,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2744528341935378,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6896619924567288,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t29570 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done .done))
def cuts : List Cut := [c28838,c29024,c29150,c29493,c29528,c29559,c29569,c29570]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28838,t28838,c28838.box),(f29024,t29024,c29024.box),(f29150,t29150,c29150.box),(f29493,t29493,c29493.box),(f29528,t29528,c29528.box),(f29559,t29559,c29559.box),(f29569,t29569,c29569.box),(f29570,t29570,c29570.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28838 : FifthStrict.CornerKernel.rawCheck f28838 t28838 c28838.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28838 : StrictCut c28838 := physical c28838 f28838 t28838 check28838
theorem check29024 : FifthStrict.CornerKernel.rawCheck f29024 t29024 c29024.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29024 : StrictCut c29024 := physical c29024 f29024 t29024 check29024
theorem check29150 : FifthStrict.CornerKernel.rawCheck f29150 t29150 c29150.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29150 : StrictCut c29150 := physical c29150 f29150 t29150 check29150
theorem check29493 : FifthStrict.CornerKernel.rawCheck f29493 t29493 c29493.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29493 : StrictCut c29493 := physical c29493 f29493 t29493 check29493
theorem check29528 : FifthStrict.CornerKernel.rawCheck f29528 t29528 c29528.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29528 : StrictCut c29528 := physical c29528 f29528 t29528 check29528
theorem check29559 : FifthStrict.CornerKernel.rawCheck f29559 t29559 c29559.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29559 : StrictCut c29559 := physical c29559 f29559 t29559 check29559
theorem check29569 : FifthStrict.CornerKernel.rawCheck f29569 t29569 c29569.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29569 : StrictCut c29569 := physical c29569 f29569 t29569 check29569
theorem check29570 : FifthStrict.CornerKernel.rawCheck f29570 t29570 c29570.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29570 : StrictCut c29570 := physical c29570 f29570 t29570 check29570
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28838
  · exact area29024
  · exact area29150
  · exact area29493
  · exact area29528
  · exact area29559
  · exact area29569
  · exact area29570
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0425
