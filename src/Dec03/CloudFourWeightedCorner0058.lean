import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0058
def c20140 : Cut := ⟨20140,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f20140 : AnnotatedLeaf := [⟨⟨170620493178797,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨58316186643543481,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13570786901205657,[4, 0, 2, 1, 11]⟩,.terminal⟩]
def t20140 : CornerProof.Search := (.branch (0,3) .done .done)
def c20362 : Cut := ⟨20362,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]⟩
def f20362 : AnnotatedLeaf := [⟨⟨19945843086326343,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24607759372693660,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27503991578907932,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t20362 : CornerProof.Search := (.branch (1,0) .done .done)
def c20478 : Cut := ⟨20478,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,0)]⟩
def f20478 : AnnotatedLeaf := [⟨⟨6584301920020113,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨26877120748090334,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨38596171369817487,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20478 : CornerProof.Search := (.branch (1,0) .done .done)
def c20485 : Cut := ⟨20485,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f20485 : AnnotatedLeaf := [⟨⟨15188336276572221,[0, 9, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨23718387509474217,[0, 9, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33150870251881496,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20485 : CornerProof.Search := (.branch (1,0) .done .done)
def c20501 : Cut := ⟨20501,[(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f20501 : AnnotatedLeaf := [⟨⟨48348869211932697,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨12365720426635825,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨11343004399359413,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20501 : CornerProof.Search := (.branch (2,0) .done .done)
def c20540 : Cut := ⟨20540,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f20540 : AnnotatedLeaf := [⟨⟨27601662693264988,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24376221677745574,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20079709666917372,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t20540 : CornerProof.Search := (.branch (2,3) .done .done)
def c20665 : Cut := ⟨20665,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f20665 : AnnotatedLeaf := [⟨⟨11262169037365325,[0, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨19842920218185941,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨40952504782376669,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20665 : CornerProof.Search := (.branch (1,3) .done .done)
def c20721 : Cut := ⟨20721,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4250715662822210,-2152720621883098)]⟩
def f20721 : AnnotatedLeaf := [⟨⟨35173712536888375,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5412733501927621,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨31471147999111938,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20721 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c20140,c20362,c20478,c20485,c20501,c20540,c20665,c20721]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20140,t20140,c20140.box),(f20362,t20362,c20362.box),(f20478,t20478,c20478.box),(f20485,t20485,c20485.box),(f20501,t20501,c20501.box),(f20540,t20540,c20540.box),(f20665,t20665,c20665.box),(f20721,t20721,c20721.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20140 : FifthStrict.CornerKernel.rawCheck f20140 t20140 c20140.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20140 : StrictCut c20140 := physical c20140 f20140 t20140 check20140
theorem check20362 : FifthStrict.CornerKernel.rawCheck f20362 t20362 c20362.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20362 : StrictCut c20362 := physical c20362 f20362 t20362 check20362
theorem check20478 : FifthStrict.CornerKernel.rawCheck f20478 t20478 c20478.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20478 : StrictCut c20478 := physical c20478 f20478 t20478 check20478
theorem check20485 : FifthStrict.CornerKernel.rawCheck f20485 t20485 c20485.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20485 : StrictCut c20485 := physical c20485 f20485 t20485 check20485
theorem check20501 : FifthStrict.CornerKernel.rawCheck f20501 t20501 c20501.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20501 : StrictCut c20501 := physical c20501 f20501 t20501 check20501
theorem check20540 : FifthStrict.CornerKernel.rawCheck f20540 t20540 c20540.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20540 : StrictCut c20540 := physical c20540 f20540 t20540 check20540
theorem check20665 : FifthStrict.CornerKernel.rawCheck f20665 t20665 c20665.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20665 : StrictCut c20665 := physical c20665 f20665 t20665 check20665
theorem check20721 : FifthStrict.CornerKernel.rawCheck f20721 t20721 c20721.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20721 : StrictCut c20721 := physical c20721 f20721 t20721 check20721
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20140
  · exact area20362
  · exact area20478
  · exact area20485
  · exact area20501
  · exact area20540
  · exact area20665
  · exact area20721
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0058
