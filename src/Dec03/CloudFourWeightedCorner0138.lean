import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0138
def c33327 : Cut := ⟨33327,[(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33327 : AnnotatedLeaf := [⟨⟨18556424739034532,[0, 2, 1, 8, 5, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨1127727071254643,[0, 6, 2, 12, 3, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23291311300925861,[0, 6, 2, 1, 4, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨29082130926712897,[0, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33327 : CornerProof.Search := (.branch (2,1) .done .done)
def c33338 : Cut := ⟨33338,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f33338 : AnnotatedLeaf := [⟨⟨10290107687018272,[2, 7, 12, 1, 8, 4, 11, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20827365715827233,[2, 7, 12, 1, 3, 4, 11, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15531612745846199,[2, 12, 1, 8, 4, 11, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25408507889236230,[2, 7, 12, 1, 5, 11, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t33338 : CornerProof.Search := (.branch (2,3) .done .done)
def c33401 : Cut := ⟨33401,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f33401 : AnnotatedLeaf := [⟨⟨10389757780748227,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10481225961146248,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4740022390108766,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46446587905924693,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33401 : CornerProof.Search := (.branch (1,0) .done .done)
def c33460 : Cut := ⟨33460,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f33460 : AnnotatedLeaf := [⟨⟨11596118072174488,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨128363686249540,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨38957684934162695,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21375427345341211,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33460 : CornerProof.Search := (.branch (2,3) .done .done)
def c33582 : Cut := ⟨33582,[(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6727251943384680,-6458161865649292),(-8159090380113836,-7479166181771017),(-8072702332061615,-7803612254326228),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f33582 : AnnotatedLeaf := [⟨⟨3627705920943066,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13183850303358534,[6, 2, 7, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨20682178959270439,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34563858854355895,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33582 : CornerProof.Search := (.branch (2,1) .done .done)
def c33659 : Cut := ⟨33659,[(61310060517579817,66026219018932111),(343100530973379353,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33659 : AnnotatedLeaf := [⟨⟨10721301554720331,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12876944400272042,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24848505667871822,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23610842415063738,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33659 : CornerProof.Search := (.branch (0,3) .done .done)
def c33684 : Cut := ⟨33684,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,8842797190035550),(-2719696793371279,-2039772595028460),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-11839963420357035,-10763603109415486),(0,679924198342819),(-3229080932824647,-2152720621883098)]⟩
def f33684 : AnnotatedLeaf := [⟨⟨2157700161919088,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36540402910214306,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12220672512697022,[0, 9, 6, 2, 10, 1, 11, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21138818453097518,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33684 : CornerProof.Search := (.branch (1,0) .done .done)
def c33759 : Cut := ⟨33759,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33759 : AnnotatedLeaf := [⟨⟨1750506012660083,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5750666612373311,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34803284189720154,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29753137223174387,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t33759 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c33327,c33338,c33401,c33460,c33582,c33659,c33684,c33759]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33327,t33327,c33327.box),(f33338,t33338,c33338.box),(f33401,t33401,c33401.box),(f33460,t33460,c33460.box),(f33582,t33582,c33582.box),(f33659,t33659,c33659.box),(f33684,t33684,c33684.box),(f33759,t33759,c33759.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33327 : FifthStrict.CornerKernel.rawCheck f33327 t33327 c33327.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33327 : StrictCut c33327 := physical c33327 f33327 t33327 check33327
theorem check33338 : FifthStrict.CornerKernel.rawCheck f33338 t33338 c33338.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33338 : StrictCut c33338 := physical c33338 f33338 t33338 check33338
theorem check33401 : FifthStrict.CornerKernel.rawCheck f33401 t33401 c33401.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33401 : StrictCut c33401 := physical c33401 f33401 t33401 check33401
theorem check33460 : FifthStrict.CornerKernel.rawCheck f33460 t33460 c33460.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33460 : StrictCut c33460 := physical c33460 f33460 t33460 check33460
theorem check33582 : FifthStrict.CornerKernel.rawCheck f33582 t33582 c33582.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33582 : StrictCut c33582 := physical c33582 f33582 t33582 check33582
theorem check33659 : FifthStrict.CornerKernel.rawCheck f33659 t33659 c33659.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33659 : StrictCut c33659 := physical c33659 f33659 t33659 check33659
theorem check33684 : FifthStrict.CornerKernel.rawCheck f33684 t33684 c33684.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33684 : StrictCut c33684 := physical c33684 f33684 t33684 check33684
theorem check33759 : FifthStrict.CornerKernel.rawCheck f33759 t33759 c33759.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33759 : StrictCut c33759 := physical c33759 f33759 t33759 check33759
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33327
  · exact area33338
  · exact area33401
  · exact area33460
  · exact area33582
  · exact area33659
  · exact area33684
  · exact area33759
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0138
