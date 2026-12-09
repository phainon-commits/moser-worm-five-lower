import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0186
def c2471 : Cut := ⟨2471,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,6458161865649291)]⟩
def f2471 : AnnotatedLeaf := [⟨⟨806643692426001,[4, 7, 9, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10377743340253665,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25878837317124199,[2, 8, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3915738571056737,[2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23466159341089270,[2, 3, 5, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7612471775978061,[2, 8, 3, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2471 : CornerProof.Search := (.branch (2,0) .done .done)
def c2486 : Cut := ⟨2486,[(0,2358079250676146),(120262041784483484,127336279536511924),(0,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f2486 : AnnotatedLeaf := [⟨⟨2295316907934227,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1761326541268788,[9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21711020961881270,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32372084457656121,[0, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨431188103094536,[0, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13486657066092990,[9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2486 : CornerProof.Search := (.branch (2,3) .done .done)
def c2546 : Cut := ⟨2546,[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f2546 : AnnotatedLeaf := [⟨⟨27114289167314563,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨1800042580342166,[0, 9, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10731601744710887,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6243173560023129,[0, 9, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13174608255230215,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12993878730306973,[0, 9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t2546 : CornerProof.Search := (.branch (1,3) .done .done)
def c2569 : Cut := ⟨2569,[(60720540704910780,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-3399620991714099),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f2569 : AnnotatedLeaf := [⟨⟨1673128334396740,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3447894769875107,[2, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9484343385469909,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8044373897771919,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19288583505309844,[2, 7, 10, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30119270145104413,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2569 : CornerProof.Search := (.branch (1,3) .done .done)
def c2586 : Cut := ⟨2586,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098),(-8839014578456656,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-679924198342820),(-1076360310941549,0)]⟩
def f2586 : AnnotatedLeaf := [⟨⟨4647856480676230,[2, 1, 11, 3, 8, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨12118759151606171,[2, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20265054480919473,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4492694359031201,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10145620105296428,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20387609460398429,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2586 : CornerProof.Search := (.branch (1,0) .done .done)
def c2699 : Cut := ⟨2699,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f2699 : AnnotatedLeaf := [⟨⟨12986546247575692,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨452612339464099,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨24986318507586657,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9565580550093097,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9837191563027512,[4, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14229344830180875,[4, 0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2699 : CornerProof.Search := (.branch (2,3) .done .done)
def c2709 : Cut := ⟨2709,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,7074237752028440),(-14278408165199213,-13938446066027803),(-9687242798473938,-9149062643003164),(-14490560223637672,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-28520395720211)]⟩
def f2709 : AnnotatedLeaf := [⟨⟨8726239850115677,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1068426337492408,[2, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5645425631589788,[2, 7, 1, 5, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31939125467130509,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14167426373913085,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10510950377686466,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2709 : CornerProof.Search := (.branch (1,0) .done .done)
def c2739 : Cut := ⟨2739,[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f2739 : AnnotatedLeaf := [⟨⟨4480778478454747,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22636314954244185,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7988989918602219,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21612943060792927,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7945112392311739,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7393455233522115,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2739 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c2471,c2486,c2546,c2569,c2586,c2699,c2709,c2739]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2471,t2471,c2471.box),(f2486,t2486,c2486.box),(f2546,t2546,c2546.box),(f2569,t2569,c2569.box),(f2586,t2586,c2586.box),(f2699,t2699,c2699.box),(f2709,t2709,c2709.box),(f2739,t2739,c2739.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2471 : FifthStrict.CornerKernel.rawCheck f2471 t2471 c2471.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2471 : StrictCut c2471 := physical c2471 f2471 t2471 check2471
theorem check2486 : FifthStrict.CornerKernel.rawCheck f2486 t2486 c2486.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2486 : StrictCut c2486 := physical c2486 f2486 t2486 check2486
theorem check2546 : FifthStrict.CornerKernel.rawCheck f2546 t2546 c2546.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2546 : StrictCut c2546 := physical c2546 f2546 t2546 check2546
theorem check2569 : FifthStrict.CornerKernel.rawCheck f2569 t2569 c2569.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2569 : StrictCut c2569 := physical c2569 f2569 t2569 check2569
theorem check2586 : FifthStrict.CornerKernel.rawCheck f2586 t2586 c2586.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2586 : StrictCut c2586 := physical c2586 f2586 t2586 check2586
theorem check2699 : FifthStrict.CornerKernel.rawCheck f2699 t2699 c2699.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2699 : StrictCut c2699 := physical c2699 f2699 t2699 check2699
theorem check2709 : FifthStrict.CornerKernel.rawCheck f2709 t2709 c2709.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2709 : StrictCut c2709 := physical c2709 f2709 t2709 check2709
theorem check2739 : FifthStrict.CornerKernel.rawCheck f2739 t2739 c2739.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2739 : StrictCut c2739 := physical c2739 f2739 t2739 check2739
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2471
  · exact area2486
  · exact area2546
  · exact area2569
  · exact area2586
  · exact area2699
  · exact area2709
  · exact area2739
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0186
