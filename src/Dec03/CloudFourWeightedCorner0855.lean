import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0855
def c32987 : Cut := ⟨32987,[(60720540704910780,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3498171010560034,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3479300207545410),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f32987 : AnnotatedLeaf := [⟨⟨34927973478004892,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3074335955665838,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9708750630908722,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24346533973348482,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32987 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done))) .done)
def c32990 : Cut := ⟨32990,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f32990 : AnnotatedLeaf := [⟨⟨30954356627221848,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨7657737131573588,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3743525749164890,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨29701974529967607,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t32990 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (0,3) (.branch (1,0) .done .done) .done) .done) .done))
def c33095 : Cut := ⟨33095,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33095 : AnnotatedLeaf := [⟨⟨22753706957689044,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9633318065630089,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11498090344784539,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28172478669824262,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33095 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done) .done)
def c33113 : Cut := ⟨33113,[(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33113 : AnnotatedLeaf := [⟨⟨22023416860999918,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨8732843280090907,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨27500479563832118,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13800854333004992,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33113 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done) .done)
def c33129 : Cut := ⟨33129,[(56593902016227524,61310060517579817),(307729342213237151,311266461089251372),(0,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f33129 : AnnotatedLeaf := [⟨⟨9337250561435624,[0, 9, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10731587271866087,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨26200598613797550,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨25788157590828673,[0, 2, 1, 3, 4]⟩,.terminal⟩]
def t33129 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,0) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done))
def c33309 : Cut := ⟨33309,[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33309 : AnnotatedLeaf := [⟨⟨25498177440120938,[0, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21981555217916366,[0, 6, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13413438408042329,[0, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11164422971848301,[0, 6, 2, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33309 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (0,0) .done (.branch (0,1) .done .done))) .done))
def c33485 : Cut := ⟨33485,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f33485 : AnnotatedLeaf := [⟨⟨504426000522805,[0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6737294754380932,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30658311749111911,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨34157561533912286,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33485 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)) .done)
def c33612 : Cut := ⟨33612,[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10878787173485114,-10538825074313705),(-9149062643003164,-8610882487532389),(-12238635570170754,-11898673470999344),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]⟩
def f33612 : AnnotatedLeaf := [⟨⟨10492365077351786,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7147649500977278,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨47833436125174788,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6584143334424081,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33612 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)) .done)
def cuts : List Cut := [c32987,c32990,c33095,c33113,c33129,c33309,c33485,c33612]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32987,t32987,c32987.box),(f32990,t32990,c32990.box),(f33095,t33095,c33095.box),(f33113,t33113,c33113.box),(f33129,t33129,c33129.box),(f33309,t33309,c33309.box),(f33485,t33485,c33485.box),(f33612,t33612,c33612.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32987 : FifthStrict.CornerKernel.rawCheck f32987 t32987 c32987.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32987 : StrictCut c32987 := physical c32987 f32987 t32987 check32987
theorem check32990 : FifthStrict.CornerKernel.rawCheck f32990 t32990 c32990.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32990 : StrictCut c32990 := physical c32990 f32990 t32990 check32990
theorem check33095 : FifthStrict.CornerKernel.rawCheck f33095 t33095 c33095.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33095 : StrictCut c33095 := physical c33095 f33095 t33095 check33095
theorem check33113 : FifthStrict.CornerKernel.rawCheck f33113 t33113 c33113.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33113 : StrictCut c33113 := physical c33113 f33113 t33113 check33113
theorem check33129 : FifthStrict.CornerKernel.rawCheck f33129 t33129 c33129.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33129 : StrictCut c33129 := physical c33129 f33129 t33129 check33129
theorem check33309 : FifthStrict.CornerKernel.rawCheck f33309 t33309 c33309.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33309 : StrictCut c33309 := physical c33309 f33309 t33309 check33309
theorem check33485 : FifthStrict.CornerKernel.rawCheck f33485 t33485 c33485.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33485 : StrictCut c33485 := physical c33485 f33485 t33485 check33485
theorem check33612 : FifthStrict.CornerKernel.rawCheck f33612 t33612 c33612.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33612 : StrictCut c33612 := physical c33612 f33612 t33612 check33612
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32987
  · exact area32990
  · exact area33095
  · exact area33113
  · exact area33129
  · exact area33309
  · exact area33485
  · exact area33612
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0855
