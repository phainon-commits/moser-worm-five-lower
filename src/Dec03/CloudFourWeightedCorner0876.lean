import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0876
def c27626 : Cut := ⟨27626,[(61310060517579817,62489100142917890),(84890853024341283,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-4391397306542157),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f27626 : AnnotatedLeaf := [⟨⟨21996533231531744,[0, 8, 5, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨198661777757589,[0, 8, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28138424510973889,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6181792667697588,[2, 10, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15542181849967124,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27626 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done) .done))
def c27653 : Cut := ⟨27653,[(66026219018932111,70742377520284405),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f27653 : AnnotatedLeaf := [⟨⟨6501807870934004,[0, 8, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14649820765058794,[0, 9, 8, 5, 10, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32182729134142651,[0, 9, 8, 5, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11067208918810228,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7656027348982256,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t27653 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)) .done)
def c27822 : Cut := ⟨27822,[(16506554754733027,18864634005409174),(148558992792597245,162707468296654125),(0,14148475504056880),(0,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f27822 : AnnotatedLeaf := [⟨⟨12193978488755295,[0, 2, 10, 1, 11, 6, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18377898086637894,[0, 9, 2, 1, 11, 6, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2131467378636798,[0, 2, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10315383833682114,[0, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29038866250215833,[0, 8, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t27822 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (1,0) .done (.branch (2,1) (.branch (0,1) .done .done) .done)) .done) .done)
def c27898 : Cut := ⟨27898,[(0,4716158501352293),(118493482346476374,120262041784483484),(0,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f27898 : AnnotatedLeaf := [⟨⟨27631997615686,[0, 9, 5, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12055832900001679,[0, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12118458659320574,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22222512187276983,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25633158293713012,[0, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t27898 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (1,3) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done) .done)
def c28012 : Cut := ⟨28012,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f28012 : AnnotatedLeaf := [⟨⟨1077476049650155,[2, 7, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15400594442431706,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9411365894775127,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20298319848908763,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25869837802162182,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28012 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (2,3) (.branch (1,3) .done .done) .done))))
def c28026 : Cut := ⟨28026,[(60131020892241743,61310060517579817),(328952055469322472,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-6799241983428197),(-3229080932824647,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f28026 : AnnotatedLeaf := [⟨⟨2874660900747890,[2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12184317727122630,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14379753874578629,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21612070176711695,[2, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21006791358767089,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28026 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)))
def c28040 : Cut := ⟨28040,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f28040 : AnnotatedLeaf := [⟨⟨12775551583240522,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨903009123179090,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8240054076602068,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21220675015233476,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28918304239672778,[2, 7, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t28040 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done) .done)
def c28155 : Cut := ⟨28155,[(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(3537118876014220,7074237752028440),(3739583090885507,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28155 : AnnotatedLeaf := [⟨⟨18286772756180837,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨759647153133712,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10985578257231579,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18657960662447812,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23367635208933993,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t28155 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done))) .done)
def cuts : List Cut := [c27626,c27653,c27822,c27898,c28012,c28026,c28040,c28155]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27626,t27626,c27626.box),(f27653,t27653,c27653.box),(f27822,t27822,c27822.box),(f27898,t27898,c27898.box),(f28012,t28012,c28012.box),(f28026,t28026,c28026.box),(f28040,t28040,c28040.box),(f28155,t28155,c28155.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27626 : FifthStrict.CornerKernel.rawCheck f27626 t27626 c27626.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27626 : StrictCut c27626 := physical c27626 f27626 t27626 check27626
theorem check27653 : FifthStrict.CornerKernel.rawCheck f27653 t27653 c27653.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27653 : StrictCut c27653 := physical c27653 f27653 t27653 check27653
theorem check27822 : FifthStrict.CornerKernel.rawCheck f27822 t27822 c27822.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27822 : StrictCut c27822 := physical c27822 f27822 t27822 check27822
theorem check27898 : FifthStrict.CornerKernel.rawCheck f27898 t27898 c27898.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27898 : StrictCut c27898 := physical c27898 f27898 t27898 check27898
theorem check28012 : FifthStrict.CornerKernel.rawCheck f28012 t28012 c28012.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28012 : StrictCut c28012 := physical c28012 f28012 t28012 check28012
theorem check28026 : FifthStrict.CornerKernel.rawCheck f28026 t28026 c28026.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28026 : StrictCut c28026 := physical c28026 f28026 t28026 check28026
theorem check28040 : FifthStrict.CornerKernel.rawCheck f28040 t28040 c28040.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28040 : StrictCut c28040 := physical c28040 f28040 t28040 check28040
theorem check28155 : FifthStrict.CornerKernel.rawCheck f28155 t28155 c28155.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28155 : StrictCut c28155 := physical c28155 f28155 t28155 check28155
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27626
  · exact area27653
  · exact area27822
  · exact area27898
  · exact area28012
  · exact area28026
  · exact area28040
  · exact area28155
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0876
