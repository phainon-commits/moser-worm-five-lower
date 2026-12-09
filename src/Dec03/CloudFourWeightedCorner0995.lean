import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0995
def c31940 : Cut := ⟨31940,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31940 : AnnotatedLeaf := [⟨⟨27633465528566410,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13099227522245055,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4817799560413476,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26507101426702993,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31940 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (1,3) (.branch (2,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done) .done) .done) .done))
def c33135 : Cut := ⟨33135,[(56593902016227524,66026219018932111),(318340698841279812,321877817717294032),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33135 : AnnotatedLeaf := [⟨⟨25445443721803500,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11452348677040072,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨28047216818778055,[0, 9, 6, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7112584820306307,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t33135 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done (.branch (2,1) (.branch (0,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done))) .done)
def c33726 : Cut := ⟨33726,[(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(5305678314021330,7074237752028440),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33726 : AnnotatedLeaf := [⟨⟨1015821627713741,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨6573399324396101,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6295371655041813,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨58173001430776279,[2, 7, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t33726 : CornerProof.Search := (.branch (1,0) (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (1,3) (.branch (0,3) (.branch (2,3) .done .done) .done) .done)) .done)) .done)
def c33997 : Cut := ⟨33997,[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]⟩
def f33997 : AnnotatedLeaf := [⟨⟨628116751798986,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12447576472002904,[0, 6, 2, 7, 10, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19418368167313813,[0, 6, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨39563532646812230,[0, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33997 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)))))
def c2442 : Cut := ⟨2442,[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f2442 : AnnotatedLeaf := [⟨⟨1592006831777564,[0, 9, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33991890604810360,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17139722288163419,[0, 2, 10, 3, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14547246131427458,[0, 9, 8, 5, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4786728181749134,[0, 9, 8, 5, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t2442 : CornerProof.Search := (.branch (0,0) (.branch (0,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done))) .done)) .done)
def c2470 : Cut := ⟨2470,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,6458161865649291)]⟩
def f2470 : AnnotatedLeaf := [⟨⟨876281880686512,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2628312559978843,[0, 8, 5, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1278591822106438,[0, 8, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5492913644138287,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨61781494131017854,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t2470 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done))
def c2498 : Cut := ⟨2498,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f2498 : AnnotatedLeaf := [⟨⟨18656491263990191,[2, 3, 1, 11, 4, 7, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13171594243361405,[9, 2, 5, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨3235378910658748,[8, 10, 1, 11, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2488616231799769,[2, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34505513388117820,[2, 10, 1, 4, 7, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t2498 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (0,3) .done .done))))) .done))
def c2531 : Cut := ⟨2531,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f2531 : AnnotatedLeaf := [⟨⟨8579531966328274,[8, 10, 1, 11, 4, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25575518826932404,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8586439551414846,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5232895622725170,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24083208070527239,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2531 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done (.branch (0,0) (.branch (2,2) (.branch (2,3) .done .done) .done) .done)) .done)))
def cuts : List Cut := [c31940,c33135,c33726,c33997,c2442,c2470,c2498,c2531]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31940,t31940,c31940.box),(f33135,t33135,c33135.box),(f33726,t33726,c33726.box),(f33997,t33997,c33997.box),(f2442,t2442,c2442.box),(f2470,t2470,c2470.box),(f2498,t2498,c2498.box),(f2531,t2531,c2531.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31940 : FifthStrict.CornerKernel.rawCheck f31940 t31940 c31940.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31940 : StrictCut c31940 := physical c31940 f31940 t31940 check31940
theorem check33135 : FifthStrict.CornerKernel.rawCheck f33135 t33135 c33135.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33135 : StrictCut c33135 := physical c33135 f33135 t33135 check33135
theorem check33726 : FifthStrict.CornerKernel.rawCheck f33726 t33726 c33726.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33726 : StrictCut c33726 := physical c33726 f33726 t33726 check33726
theorem check33997 : FifthStrict.CornerKernel.rawCheck f33997 t33997 c33997.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33997 : StrictCut c33997 := physical c33997 f33997 t33997 check33997
theorem check2442 : FifthStrict.CornerKernel.rawCheck f2442 t2442 c2442.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2442 : StrictCut c2442 := physical c2442 f2442 t2442 check2442
theorem check2470 : FifthStrict.CornerKernel.rawCheck f2470 t2470 c2470.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2470 : StrictCut c2470 := physical c2470 f2470 t2470 check2470
theorem check2498 : FifthStrict.CornerKernel.rawCheck f2498 t2498 c2498.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2498 : StrictCut c2498 := physical c2498 f2498 t2498 check2498
theorem check2531 : FifthStrict.CornerKernel.rawCheck f2531 t2531 c2531.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2531 : StrictCut c2531 := physical c2531 f2531 t2531 check2531
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31940
  · exact area33135
  · exact area33726
  · exact area33997
  · exact area2442
  · exact area2470
  · exact area2498
  · exact area2531
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0995
