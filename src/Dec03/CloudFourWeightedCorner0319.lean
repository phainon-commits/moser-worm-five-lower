import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0319
def c11079 : Cut := ⟨11079,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6475212854126486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11079 : AnnotatedLeaf := [⟨⟨9352171815663434,[4, 9, 5, 6, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7734553697352157,[4, 0, 5, 10, 1, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨23530283177850840,[4, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨31440585347061503,[5, 6, 10, 1, 11, 7, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t11079 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c11107 : Cut := ⟨11107,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-16712900731152394,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11107 : AnnotatedLeaf := [⟨⟨16132822959725818,[8, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9304868373773269,[0, 9, 2, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24019147236058097,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22600755468370750,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t11107 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c11109 : Cut := ⟨11109,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,0),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11109 : AnnotatedLeaf := [⟨⟨7221443315595900,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15708602049474038,[0, 8, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26990637426311045,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22136911246546950,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩]
def t11109 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c11137 : Cut := ⟨11137,[(0,2358079250676146),(125567720098504814,127336279536511924),(0,14148475504056880),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,6458161865649291)]⟩
def f11137 : AnnotatedLeaf := [⟨⟨23126101396310590,[0, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2895954352131662,[2, 8, 5, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10134089593213667,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35901448696272015,[2, 8, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t11137 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c11189 : Cut := ⟨11189,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f11189 : AnnotatedLeaf := [⟨⟨14664217440002008,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22810373914331599,[0, 9, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30648652356573533,[2, 1, 11, 6, 4, 7, 0, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3934350327020794,[2, 5, 1, 11, 4, 7, 0, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t11189 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c11289 : Cut := ⟨11289,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11289 : AnnotatedLeaf := [⟨⟨32429250733797016,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10832152085916670,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15899529109128193,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12896662109086055,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11289 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def c11310 : Cut := ⟨11310,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11310 : AnnotatedLeaf := [⟨⟨28404446937301171,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2200837658963513,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20427948114602344,[0, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21024361327060906,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11310 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c11371 : Cut := ⟨11371,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f11371 : AnnotatedLeaf := [⟨⟨1955645408032373,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5522125720703669,[0, 9, 6, 2, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28378736543171209,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36201086366020683,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t11371 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c11079,c11107,c11109,c11137,c11189,c11289,c11310,c11371]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11079,t11079,c11079.box),(f11107,t11107,c11107.box),(f11109,t11109,c11109.box),(f11137,t11137,c11137.box),(f11189,t11189,c11189.box),(f11289,t11289,c11289.box),(f11310,t11310,c11310.box),(f11371,t11371,c11371.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11079 : FifthStrict.CornerKernel.rawCheck f11079 t11079 c11079.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11079 : StrictCut c11079 := physical c11079 f11079 t11079 check11079
theorem check11107 : FifthStrict.CornerKernel.rawCheck f11107 t11107 c11107.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11107 : StrictCut c11107 := physical c11107 f11107 t11107 check11107
theorem check11109 : FifthStrict.CornerKernel.rawCheck f11109 t11109 c11109.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11109 : StrictCut c11109 := physical c11109 f11109 t11109 check11109
theorem check11137 : FifthStrict.CornerKernel.rawCheck f11137 t11137 c11137.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11137 : StrictCut c11137 := physical c11137 f11137 t11137 check11137
theorem check11189 : FifthStrict.CornerKernel.rawCheck f11189 t11189 c11189.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11189 : StrictCut c11189 := physical c11189 f11189 t11189 check11189
theorem check11289 : FifthStrict.CornerKernel.rawCheck f11289 t11289 c11289.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11289 : StrictCut c11289 := physical c11289 f11289 t11289 check11289
theorem check11310 : FifthStrict.CornerKernel.rawCheck f11310 t11310 c11310.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11310 : StrictCut c11310 := physical c11310 f11310 t11310 check11310
theorem check11371 : FifthStrict.CornerKernel.rawCheck f11371 t11371 c11371.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11371 : StrictCut c11371 := physical c11371 f11371 t11371 check11371
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11079
  · exact area11107
  · exact area11109
  · exact area11137
  · exact area11189
  · exact area11289
  · exact area11310
  · exact area11371
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0319
