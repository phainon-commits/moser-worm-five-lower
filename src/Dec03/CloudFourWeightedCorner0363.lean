import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0363
def c33427 : Cut := ⟨33427,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]⟩
def f33427 : AnnotatedLeaf := [⟨⟨1865417264813266,[0, 9, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨5346226282839427,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨30306846120141459,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34539104370133783,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33427 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c33498 : Cut := ⟨33498,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-3399620991714099,-2719696793371279),(-2690900777353873,-1076360310941549)]⟩
def f33498 : AnnotatedLeaf := [⟨⟨23931367779884151,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨544758509403278,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38809942655033346,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8771525093607159,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33498 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
def c33500 : Cut := ⟨33500,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12578597669342164,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2690900777353873,-1076360310941549)]⟩
def f33500 : AnnotatedLeaf := [⟨⟨20026707651591888,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20373035904434888,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20869389004963601,[6, 2, 7, 1, 11, 3, 5, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10788461476937557,[6, 2, 1, 11, 8, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t33500 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done .done))
def c33552 : Cut := ⟨33552,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9056496016550159,12916323731298582),(-10878787173485114,0),(-3578280680443729,0)]⟩
def f33552 : AnnotatedLeaf := [⟨⟨28323772667763741,[2, 6, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13354315152134209,[9, 6, 10, 1, 4]⟩,.terminal⟩,⟨⟨2581401192762707,[9, 10, 1, 11, 8]⟩,.terminal⟩,⟨⟨27798105025267277,[9, 10, 1, 8]⟩,.terminal⟩]
def t33552 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c33611 : Cut := ⟨33611,[(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-2039772595028460,0),(-3229080932824647,-2152720621883098)]⟩
def f33611 : AnnotatedLeaf := [⟨⟨2921735838702492,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨15368185762280208,[6, 2, 10, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨14953668183566346,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38814004253378888,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33611 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c33647 : Cut := ⟨33647,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f33647 : AnnotatedLeaf := [⟨⟨2832141876233930,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩,⟨⟨25666670072547795,[2, 1, 11, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22451833917258132,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21106948171888077,[4, 0, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t33647 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
def c33685 : Cut := ⟨33685,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f33685 : AnnotatedLeaf := [⟨⟨12074732177821779,[0, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23673595644329113,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19701081165547635,[0, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16608185050229407,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t33685 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c33710 : Cut := ⟨33710,[(56593902016227524,66026219018932111),(346637649849393573,350174768725407793),(0,14148475504056880),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f33710 : AnnotatedLeaf := [⟨⟨9845795734321608,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23989504423214703,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨23717255628787070,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14505038251604553,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33710 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def cuts : List Cut := [c33427,c33498,c33500,c33552,c33611,c33647,c33685,c33710]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33427,t33427,c33427.box),(f33498,t33498,c33498.box),(f33500,t33500,c33500.box),(f33552,t33552,c33552.box),(f33611,t33611,c33611.box),(f33647,t33647,c33647.box),(f33685,t33685,c33685.box),(f33710,t33710,c33710.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33427 : FifthStrict.CornerKernel.rawCheck f33427 t33427 c33427.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33427 : StrictCut c33427 := physical c33427 f33427 t33427 check33427
theorem check33498 : FifthStrict.CornerKernel.rawCheck f33498 t33498 c33498.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33498 : StrictCut c33498 := physical c33498 f33498 t33498 check33498
theorem check33500 : FifthStrict.CornerKernel.rawCheck f33500 t33500 c33500.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33500 : StrictCut c33500 := physical c33500 f33500 t33500 check33500
theorem check33552 : FifthStrict.CornerKernel.rawCheck f33552 t33552 c33552.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33552 : StrictCut c33552 := physical c33552 f33552 t33552 check33552
theorem check33611 : FifthStrict.CornerKernel.rawCheck f33611 t33611 c33611.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33611 : StrictCut c33611 := physical c33611 f33611 t33611 check33611
theorem check33647 : FifthStrict.CornerKernel.rawCheck f33647 t33647 c33647.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33647 : StrictCut c33647 := physical c33647 f33647 t33647 check33647
theorem check33685 : FifthStrict.CornerKernel.rawCheck f33685 t33685 c33685.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33685 : StrictCut c33685 := physical c33685 f33685 t33685 check33685
theorem check33710 : FifthStrict.CornerKernel.rawCheck f33710 t33710 c33710.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33710 : StrictCut c33710 := physical c33710 f33710 t33710 check33710
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33427
  · exact area33498
  · exact area33500
  · exact area33552
  · exact area33611
  · exact area33647
  · exact area33685
  · exact area33710
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0363
