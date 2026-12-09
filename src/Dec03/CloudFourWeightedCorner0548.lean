import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0548
def c27850 : Cut := ⟨27850,[(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27850 : AnnotatedLeaf := [⟨⟨15989533567810460,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22968657498892757,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14136166708755522,[2, 8, 10, 1, 5, 6, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18963236262469196,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27850 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c27857 : Cut := ⟨27857,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f27857 : AnnotatedLeaf := [⟨⟨10659370513262300,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33411592242575257,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15088864890374587,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12897766391715791,[0, 9, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27857 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (1,3) .done .done) .done))
def c27925 : Cut := ⟨27925,[(9432317002704587,14148475504056880),(145021873916583025,162707468296654125),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(8610882487532388,12029702594673945),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]⟩
def f27925 : AnnotatedLeaf := [⟨⟨22575712018278812,[0, 2, 3, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨22232463002948162,[0, 8, 10, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨2134405527033694,[4, 0, 9, 8, 1, 11]⟩,.terminal⟩,⟨⟨25115013489667266,[0, 9, 8, 10, 1, 11, 6, 7]⟩,(.rotate 5 .terminal)⟩]
def t27925 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
def c27985 : Cut := ⟨27985,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27985 : AnnotatedLeaf := [⟨⟨15232025156125387,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨4431667485603788,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3028478427688171,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨49365422968510589,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t27985 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c28070 : Cut := ⟨28070,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(10763603109415485,17221764975064777),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f28070 : AnnotatedLeaf := [⟨⟨12438348992683189,[5, 0, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31080052236936947,[4, 12, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13153967586765441,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15385225221542357,[4, 0, 7, 1, 11]⟩,.terminal⟩]
def t28070 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
def c28109 : Cut := ⟨28109,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f28109 : AnnotatedLeaf := [⟨⟨14976809927214001,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17397230422091132,[0, 9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨22343317076477774,[0, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17340236612145027,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28109 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c28159 : Cut := ⟨28159,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28159 : AnnotatedLeaf := [⟨⟨31669758544118828,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22220811001761853,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6814016564423341,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11353007927623912,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28159 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)
def c28253 : Cut := ⟨28253,[(63668139768255964,64847179393594037),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-11839963420357035),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]⟩
def f28253 : AnnotatedLeaf := [⟨⟨13874895816721972,[0, 9, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨26437727257467038,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29563000218880794,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2181970744858131,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t28253 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def cuts : List Cut := [c27850,c27857,c27925,c27985,c28070,c28109,c28159,c28253]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27850,t27850,c27850.box),(f27857,t27857,c27857.box),(f27925,t27925,c27925.box),(f27985,t27985,c27985.box),(f28070,t28070,c28070.box),(f28109,t28109,c28109.box),(f28159,t28159,c28159.box),(f28253,t28253,c28253.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27850 : FifthStrict.CornerKernel.rawCheck f27850 t27850 c27850.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27850 : StrictCut c27850 := physical c27850 f27850 t27850 check27850
theorem check27857 : FifthStrict.CornerKernel.rawCheck f27857 t27857 c27857.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27857 : StrictCut c27857 := physical c27857 f27857 t27857 check27857
theorem check27925 : FifthStrict.CornerKernel.rawCheck f27925 t27925 c27925.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27925 : StrictCut c27925 := physical c27925 f27925 t27925 check27925
theorem check27985 : FifthStrict.CornerKernel.rawCheck f27985 t27985 c27985.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27985 : StrictCut c27985 := physical c27985 f27985 t27985 check27985
theorem check28070 : FifthStrict.CornerKernel.rawCheck f28070 t28070 c28070.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28070 : StrictCut c28070 := physical c28070 f28070 t28070 check28070
theorem check28109 : FifthStrict.CornerKernel.rawCheck f28109 t28109 c28109.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28109 : StrictCut c28109 := physical c28109 f28109 t28109 check28109
theorem check28159 : FifthStrict.CornerKernel.rawCheck f28159 t28159 c28159.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28159 : StrictCut c28159 := physical c28159 f28159 t28159 check28159
theorem check28253 : FifthStrict.CornerKernel.rawCheck f28253 t28253 c28253.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28253 : StrictCut c28253 := physical c28253 f28253 t28253 check28253
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27850
  · exact area27857
  · exact area27925
  · exact area27985
  · exact area28070
  · exact area28109
  · exact area28159
  · exact area28253
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0548
