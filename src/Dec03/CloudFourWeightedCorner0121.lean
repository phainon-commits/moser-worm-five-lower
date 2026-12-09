import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0121
def c27454 : Cut := ⟨27454,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-21757574346970227,-13598483966856393),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f27454 : AnnotatedLeaf := [⟨⟨42167141803775097,[2, 10, 1, 11, 7, 12, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11529562784487734,[5, 6, 10, 1, 11, 12, 4, 0, 9]⟩,(.cut 0 5 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8684031601320771,[5, 6, 10, 1, 4, 0, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9676857848344332,[5, 6, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t27454 : CornerProof.Search := (.branch (2,3) .done .done)
def c27481 : Cut := ⟨27481,[(16506554754733027,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(9412620498956287,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f27481 : AnnotatedLeaf := [⟨⟨4286614323826340,[9, 2, 10, 1, 6, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21568498174576059,[9, 2, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10262049324591031,[7, 0, 9, 2, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨35940432214934504,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t27481 : CornerProof.Search := (.branch (1,3) .done .done)
def c27488 : Cut := ⟨27488,[(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f27488 : AnnotatedLeaf := [⟨⟨2131944976370081,[9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨23150870329569999,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨17187140220265641,[5, 6, 1, 4, 9]⟩,.terminal⟩,⟨⟨29587638511722212,[9, 2, 1, 4]⟩,.terminal⟩]
def t27488 : CornerProof.Search := (.branch (2,0) .done .done)
def c27497 : Cut := ⟨27497,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-11977396707737753,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f27497 : AnnotatedLeaf := [⟨⟨10449151633760869,[5, 1, 11, 4, 9]⟩,.terminal⟩,⟨⟨18136530961366032,[9, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34446119446275019,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨9025791996526014,[9, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t27497 : CornerProof.Search := (.branch (2,0) .done .done)
def c27607 : Cut := ⟨27607,[(16506554754733027,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]⟩
def f27607 : AnnotatedLeaf := [⟨⟨20513057624335601,[2, 1, 9, 7, 8, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32091755701093827,[2, 12, 1, 4, 11]⟩,.terminal⟩,⟨⟨17523965877548561,[2, 6, 1, 9, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1928814834949944,[2, 6, 12, 1, 9, 7, 8, 0]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t27607 : CornerProof.Search := (.branch (1,3) .done .done)
def c27608 : Cut := ⟨27608,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-13598483966856393),(-10477016366983779,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f27608 : AnnotatedLeaf := [⟨⟨21795972830026721,[5, 6, 12, 1, 7, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12740884674748875,[2, 1, 7, 10, 8, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2828299116801481,[5, 1, 7, 4, 11]⟩,.terminal⟩,⟨⟨34692437416350857,[11, 5, 6, 1, 7, 10]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t27608 : CornerProof.Search := (.branch (1,0) .done .done)
def c27654 : Cut := ⟨27654,[(66026219018932111,70742377520284405),(91965090776369723,113187804032455044),(10611356628042660,14148475504056880),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12275275595731144,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]⟩
def f27654 : AnnotatedLeaf := [⟨⟨14247783489574708,[0, 9, 8, 2, 10, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27689743230085972,[0, 8, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨30000405235016140,[0, 2, 10, 11, 7]⟩,.terminal⟩,⟨⟨119662083251114,[5, 10, 1, 3, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t27654 : CornerProof.Search := (.branch (1,0) .done .done)
def c27743 : Cut := ⟨27743,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,0),(87790649120169,4305441243766194)]⟩
def f27743 : AnnotatedLeaf := [⟨⟨17036094244564841,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15142387742927620,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 11 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨20848433915172043,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19030678135263430,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩]
def t27743 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c27454,c27481,c27488,c27497,c27607,c27608,c27654,c27743]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27454,t27454,c27454.box),(f27481,t27481,c27481.box),(f27488,t27488,c27488.box),(f27497,t27497,c27497.box),(f27607,t27607,c27607.box),(f27608,t27608,c27608.box),(f27654,t27654,c27654.box),(f27743,t27743,c27743.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27454 : FifthStrict.CornerKernel.rawCheck f27454 t27454 c27454.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27454 : StrictCut c27454 := physical c27454 f27454 t27454 check27454
theorem check27481 : FifthStrict.CornerKernel.rawCheck f27481 t27481 c27481.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27481 : StrictCut c27481 := physical c27481 f27481 t27481 check27481
theorem check27488 : FifthStrict.CornerKernel.rawCheck f27488 t27488 c27488.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27488 : StrictCut c27488 := physical c27488 f27488 t27488 check27488
theorem check27497 : FifthStrict.CornerKernel.rawCheck f27497 t27497 c27497.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27497 : StrictCut c27497 := physical c27497 f27497 t27497 check27497
theorem check27607 : FifthStrict.CornerKernel.rawCheck f27607 t27607 c27607.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27607 : StrictCut c27607 := physical c27607 f27607 t27607 check27607
theorem check27608 : FifthStrict.CornerKernel.rawCheck f27608 t27608 c27608.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27608 : StrictCut c27608 := physical c27608 f27608 t27608 check27608
theorem check27654 : FifthStrict.CornerKernel.rawCheck f27654 t27654 c27654.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27654 : StrictCut c27654 := physical c27654 f27654 t27654 check27654
theorem check27743 : FifthStrict.CornerKernel.rawCheck f27743 t27743 c27743.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27743 : StrictCut c27743 := physical c27743 f27743 t27743 check27743
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27454
  · exact area27481
  · exact area27488
  · exact area27497
  · exact area27607
  · exact area27608
  · exact area27654
  · exact area27743
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0121
