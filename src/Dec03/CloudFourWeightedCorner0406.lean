import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0406
def c34716 : Cut := ⟨34716,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f34716 : AnnotatedLeaf := [⟨⟨12685708170067108,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34337347571217273,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8070817241414805,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2419811824379683,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14543909230849064,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t34716 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c34804 : Cut := ⟨34804,[(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]⟩
def f34804 : AnnotatedLeaf := [⟨⟨11857788523566978,[2, 0, 7, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17592894802910957,[2, 12, 1, 8, 4]⟩,.terminal⟩,⟨⟨11349809363082162,[2, 7, 1, 9, 10, 6, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7023427750142982,[2, 7, 1, 9, 5, 6, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24233673598224855,[2, 7, 12, 1, 4]⟩,.terminal⟩]
def t34804 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) .done .done))
def c2444 : Cut := ⟨2444,[(56593902016227524,58951981266903670),(86659412462348393,88427971900355503),(0,7074237752028440),(10878787173485113,16318180760227669),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f2444 : AnnotatedLeaf := [⟨⟨2440816610621928,[2, 5, 10, 11, 7, 12, 0]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨18130247376914205,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨5915392073783865,[2, 5, 10, 11, 4, 0, 8]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1179557666300561,[2, 10, 11, 7, 12, 0, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨20847618583495503,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23543961726811871,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t2444 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) .done .done))
def c2452 : Cut := ⟨2452,[(66026219018932111,68384298269608258),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-9903721825362382,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]⟩
def f2452 : AnnotatedLeaf := [⟨⟨22874543579722977,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨2542799651406213,[0, 5, 10, 3, 4]⟩,.terminal⟩,⟨⟨2882785250360478,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18789481624237719,[0, 8, 5, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨2439714705893900,[0, 8, 5, 10, 1, 11, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨22528269226306646,[0, 2, 10, 1, 3, 7]⟩,.terminal⟩]
def t2452 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c2497 : Cut := ⟨2497,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f2497 : AnnotatedLeaf := [⟨⟨11256382585129128,[9, 8, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8217602587624513,[9, 8, 1, 4, 7, 12]⟩,(.cut 2 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13009699924820601,[9, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5004268040537005,[9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6938227571528476,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27631413328288209,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t2497 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c2671 : Cut := ⟨2671,[(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4563230168740642),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f2671 : AnnotatedLeaf := [⟨⟨3959934231668772,[0, 9, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨3833366580950626,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨6732486783476345,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17894462751488713,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨28022696872553264,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11614646817790213,[0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2671 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c2751 : Cut := ⟨2751,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f2751 : AnnotatedLeaf := [⟨⟨20621359467598667,[6, 2, 7, 10, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨2508006065664247,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨5908126506577020,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10839295000266310,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21302094764234376,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10878712233587313,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩]
def t2751 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c2753 : Cut := ⟨2753,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f2753 : AnnotatedLeaf := [⟨⟨1114818602915913,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10332864007522263,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨19261444328813596,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8802560596392231,[6, 2, 7, 10, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20213833801563327,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12332072700720603,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2753 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
def cuts : List Cut := [c34716,c34804,c2444,c2452,c2497,c2671,c2751,c2753]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34716,t34716,c34716.box),(f34804,t34804,c34804.box),(f2444,t2444,c2444.box),(f2452,t2452,c2452.box),(f2497,t2497,c2497.box),(f2671,t2671,c2671.box),(f2751,t2751,c2751.box),(f2753,t2753,c2753.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34716 : FifthStrict.CornerKernel.rawCheck f34716 t34716 c34716.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34716 : StrictCut c34716 := physical c34716 f34716 t34716 check34716
theorem check34804 : FifthStrict.CornerKernel.rawCheck f34804 t34804 c34804.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34804 : StrictCut c34804 := physical c34804 f34804 t34804 check34804
theorem check2444 : FifthStrict.CornerKernel.rawCheck f2444 t2444 c2444.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2444 : StrictCut c2444 := physical c2444 f2444 t2444 check2444
theorem check2452 : FifthStrict.CornerKernel.rawCheck f2452 t2452 c2452.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2452 : StrictCut c2452 := physical c2452 f2452 t2452 check2452
theorem check2497 : FifthStrict.CornerKernel.rawCheck f2497 t2497 c2497.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2497 : StrictCut c2497 := physical c2497 f2497 t2497 check2497
theorem check2671 : FifthStrict.CornerKernel.rawCheck f2671 t2671 c2671.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2671 : StrictCut c2671 := physical c2671 f2671 t2671 check2671
theorem check2751 : FifthStrict.CornerKernel.rawCheck f2751 t2751 c2751.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2751 : StrictCut c2751 := physical c2751 f2751 t2751 check2751
theorem check2753 : FifthStrict.CornerKernel.rawCheck f2753 t2753 c2753.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2753 : StrictCut c2753 := physical c2753 f2753 t2753 check2753
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34716
  · exact area34804
  · exact area2444
  · exact area2452
  · exact area2497
  · exact area2671
  · exact area2751
  · exact area2753
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0406
