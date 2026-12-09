import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0758
def c32183 : Cut := ⟨32183,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f32183 : AnnotatedLeaf := [⟨⟨26332442681839123,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15186169648834689,[0, 9, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12801118698469089,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11929115741831737,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5808747266953296,[0, 9, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t32183 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))
def c32225 : Cut := ⟨32225,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-16165365338247675,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f32225 : AnnotatedLeaf := [⟨⟨14908287607877952,[0, 8, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7264093124643039,[0, 8, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18801685514536765,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19210557020469785,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11872970770400393,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t32225 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done))
def c32276 : Cut := ⟨32276,[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f32276 : AnnotatedLeaf := [⟨⟨14276476247059858,[0, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨29064606736015655,[0, 2, 10, 1, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨9982292705325398,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18395123742723036,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨339094606803986,[0, 9, 5, 1, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t32276 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done))
def c32386 : Cut := ⟨32386,[(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9202471731704074),(-5439393586742557,0),(0,4250771867745559)]⟩
def f32386 : AnnotatedLeaf := [⟨⟨18821179885149012,[4, 7, 2, 1, 11]⟩,.terminal⟩,⟨⟨18418621273374619,[4, 0, 2, 5, 10, 1, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨28307777943249770,[4, 0, 2, 1, 11, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4131405360613782,[4, 0, 8, 5, 1, 11, 12]⟩,(.cut 1 3 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2378609575540751,[4, 0, 8, 1, 12]⟩,.terminal⟩]
def t32386 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done)
def c32494 : Cut := ⟨32494,[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32494 : AnnotatedLeaf := [⟨⟨14313435898392040,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9794088223440395,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5543234854305126,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1131425068112095,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨41275409993678277,[0, 9, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32494 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)
def c32797 : Cut := ⟨32797,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f32797 : AnnotatedLeaf := [⟨⟨14137554177728722,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25406513623263637,[2, 1, 11, 8, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨21394346426943839,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨244883337824661,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10874296472167075,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t32797 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,3) (.branch (0,1) .done .done) .done)) .done)
def c32862 : Cut := ⟨32862,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f32862 : AnnotatedLeaf := [⟨⟨339669770859266,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9757035992376258,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14955731063324195,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27050940220026912,[0, 9, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19954216991341301,[2, 7, 10, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t32862 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c33007 : Cut := ⟨33007,[(62489100142917890,63668139768255964),(328952055469322472,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33007 : AnnotatedLeaf := [⟨⟨15055000745394250,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30326922302569072,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨5873824852155727,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5572415358528670,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15229430779280215,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33007 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done))
def cuts : List Cut := [c32183,c32225,c32276,c32386,c32494,c32797,c32862,c33007]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32183,t32183,c32183.box),(f32225,t32225,c32225.box),(f32276,t32276,c32276.box),(f32386,t32386,c32386.box),(f32494,t32494,c32494.box),(f32797,t32797,c32797.box),(f32862,t32862,c32862.box),(f33007,t33007,c33007.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32183 : FifthStrict.CornerKernel.rawCheck f32183 t32183 c32183.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32183 : StrictCut c32183 := physical c32183 f32183 t32183 check32183
theorem check32225 : FifthStrict.CornerKernel.rawCheck f32225 t32225 c32225.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32225 : StrictCut c32225 := physical c32225 f32225 t32225 check32225
theorem check32276 : FifthStrict.CornerKernel.rawCheck f32276 t32276 c32276.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32276 : StrictCut c32276 := physical c32276 f32276 t32276 check32276
theorem check32386 : FifthStrict.CornerKernel.rawCheck f32386 t32386 c32386.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32386 : StrictCut c32386 := physical c32386 f32386 t32386 check32386
theorem check32494 : FifthStrict.CornerKernel.rawCheck f32494 t32494 c32494.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32494 : StrictCut c32494 := physical c32494 f32494 t32494 check32494
theorem check32797 : FifthStrict.CornerKernel.rawCheck f32797 t32797 c32797.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32797 : StrictCut c32797 := physical c32797 f32797 t32797 check32797
theorem check32862 : FifthStrict.CornerKernel.rawCheck f32862 t32862 c32862.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32862 : StrictCut c32862 := physical c32862 f32862 t32862 check32862
theorem check33007 : FifthStrict.CornerKernel.rawCheck f33007 t33007 c33007.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33007 : StrictCut c33007 := physical c33007 f33007 t33007 check33007
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32183
  · exact area32225
  · exact area32276
  · exact area32386
  · exact area32494
  · exact area32797
  · exact area32862
  · exact area33007
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0758
