import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0760
def c34095 : Cut := ⟨34095,[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34095 : AnnotatedLeaf := [⟨⟨14111588497835942,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5784355477356725,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3782251081685690,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20985729839792795,[0, 9, 5, 10, 1, 11, 3, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27393669141256780,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34095 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done))
def c2493 : Cut := ⟨2493,[(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,14148475504056880),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-10878787173485114,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f2493 : AnnotatedLeaf := [⟨⟨170053111513289,[9, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨117387296947544,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17324230856462,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13840412353024333,[0, 8, 5, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨52133907672885625,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5778509372700680,[0, 8, 5, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t2493 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done)
def c2558 : Cut := ⟨2558,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f2558 : AnnotatedLeaf := [⟨⟨12576546391367633,[4, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨14744229702762795,[9, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17012820595452134,[2, 10, 1, 5, 12, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15298273121942280,[4, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2423798771061789,[4, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10001925455341303,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2558 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,0) .done .done))))
def c2564 : Cut := ⟨2564,[(60131020892241743,61310060517579817),(328952055469322472,339563412097365133),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f2564 : AnnotatedLeaf := [⟨⟨11599306272022002,[2, 7, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14541409120563824,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4999416551845036,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4722912251809800,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15085971994143853,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21108577847543417,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2564 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done)))
def c2591 : Cut := ⟨2591,[(61310060517579817,62489100142917890),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-6799241983428197),(-3229080932824647,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f2591 : AnnotatedLeaf := [⟨⟨7378923321247270,[2, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1195791090511592,[4, 0, 9, 6, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4003357943279236,[5, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15015060836356157,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37419467260256466,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7044993586277211,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2591 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done)
def c2624 : Cut := ⟨2624,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-6458161865649292,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]⟩
def f2624 : AnnotatedLeaf := [⟨⟨7308017560471115,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11340060547069583,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6161623104789818,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25426038997462500,[0, 2, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨12536278721745247,[0, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨9285575106389670,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2624 : CornerProof.Search := (.branch (2,1) (.branch (0,0) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done)
def c2631 : Cut := ⟨2631,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f2631 : AnnotatedLeaf := [⟨⟨7842660480708162,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14004622616477929,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27720779300529236,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8861239536372953,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10153842237064126,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3474449866775529,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2631 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) (.branch (2,3) .done .done)))
def c2783 : Cut := ⟨2783,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(1768559438007110,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f2783 : AnnotatedLeaf := [⟨⟨79393849665129,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9880588373434263,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28232616180193444,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13096846510068413,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6278730812111151,[2, 7, 10, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14489418312455533,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2783 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done (.branch (2,0) .done .done)) (.branch (0,0) .done .done))
def cuts : List Cut := [c34095,c2493,c2558,c2564,c2591,c2624,c2631,c2783]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34095,t34095,c34095.box),(f2493,t2493,c2493.box),(f2558,t2558,c2558.box),(f2564,t2564,c2564.box),(f2591,t2591,c2591.box),(f2624,t2624,c2624.box),(f2631,t2631,c2631.box),(f2783,t2783,c2783.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34095 : FifthStrict.CornerKernel.rawCheck f34095 t34095 c34095.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34095 : StrictCut c34095 := physical c34095 f34095 t34095 check34095
theorem check2493 : FifthStrict.CornerKernel.rawCheck f2493 t2493 c2493.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2493 : StrictCut c2493 := physical c2493 f2493 t2493 check2493
theorem check2558 : FifthStrict.CornerKernel.rawCheck f2558 t2558 c2558.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2558 : StrictCut c2558 := physical c2558 f2558 t2558 check2558
theorem check2564 : FifthStrict.CornerKernel.rawCheck f2564 t2564 c2564.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2564 : StrictCut c2564 := physical c2564 f2564 t2564 check2564
theorem check2591 : FifthStrict.CornerKernel.rawCheck f2591 t2591 c2591.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2591 : StrictCut c2591 := physical c2591 f2591 t2591 check2591
theorem check2624 : FifthStrict.CornerKernel.rawCheck f2624 t2624 c2624.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2624 : StrictCut c2624 := physical c2624 f2624 t2624 check2624
theorem check2631 : FifthStrict.CornerKernel.rawCheck f2631 t2631 c2631.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2631 : StrictCut c2631 := physical c2631 f2631 t2631 check2631
theorem check2783 : FifthStrict.CornerKernel.rawCheck f2783 t2783 c2783.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2783 : StrictCut c2783 := physical c2783 f2783 t2783 check2783
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34095
  · exact area2493
  · exact area2558
  · exact area2564
  · exact area2591
  · exact area2624
  · exact area2631
  · exact area2783
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0760
