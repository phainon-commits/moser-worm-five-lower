import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0149
def c9550 : Cut := ⟨9550,[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(9116245452950469,16304508552334914),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f9550 : AnnotatedLeaf := [⟨⟨577797204500044,[9, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2265162318038829,[9, 7, 10, 1, 11, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2811080666475742,[9, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨103171991085911,[5, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨66300381857827407,[9, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t9550 : CornerProof.Search := (.branch (2,3) .done .done)
def c9601 : Cut := ⟨9601,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f9601 : AnnotatedLeaf := [⟨⟨6432750034535875,[5, 0, 9, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6544927711667052,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16878621884397363,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18936149092294398,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23265145315033245,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t9601 : CornerProof.Search := (.branch (1,0) .done .done)
def c9623 : Cut := ⟨9623,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f9623 : AnnotatedLeaf := [⟨⟨25451515294671064,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1483825539385498,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨126740660874690,[2, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33189346596007800,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11806165946988882,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t9623 : CornerProof.Search := (.branch (1,3) .done .done)
def c9692 : Cut := ⟨9692,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9692 : AnnotatedLeaf := [⟨⟨9246512540546521,[4, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12072601434766078,[6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨14312409279536346,[4, 9, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24351254586102561,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12074816196976428,[4, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t9692 : CornerProof.Search := (.branch (0,0) .done .done)
def c9738 : Cut := ⟨9738,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9738 : AnnotatedLeaf := [⟨⟨11205948538313260,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2434137592230552,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17015569863882236,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15242762458212979,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26159175585288907,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t9738 : CornerProof.Search := (.branch (2,3) .done .done)
def c10172 : Cut := ⟨10172,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10172 : AnnotatedLeaf := [⟨⟨26435858417329806,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13573398254840193,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13210493729658752,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6347749521166699,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12490094114932483,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t10172 : CornerProof.Search := (.branch (2,1) .done .done)
def c10174 : Cut := ⟨10174,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-2152720621883098,0),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10174 : AnnotatedLeaf := [⟨⟨26435858417329806,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13573398254840193,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13210493729658752,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6347749521166699,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12490094114932483,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t10174 : CornerProof.Search := (.branch (2,1) .done .done)
def c10178 : Cut := ⟨10178,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10178 : AnnotatedLeaf := [⟨⟨9400313710412956,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3285354238830971,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5515373852084721,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31915889054781098,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21940663181818188,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t10178 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c9550,c9601,c9623,c9692,c9738,c10172,c10174,c10178]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9550,t9550,c9550.box),(f9601,t9601,c9601.box),(f9623,t9623,c9623.box),(f9692,t9692,c9692.box),(f9738,t9738,c9738.box),(f10172,t10172,c10172.box),(f10174,t10174,c10174.box),(f10178,t10178,c10178.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9550 : FifthStrict.CornerKernel.rawCheck f9550 t9550 c9550.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9550 : StrictCut c9550 := physical c9550 f9550 t9550 check9550
theorem check9601 : FifthStrict.CornerKernel.rawCheck f9601 t9601 c9601.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9601 : StrictCut c9601 := physical c9601 f9601 t9601 check9601
theorem check9623 : FifthStrict.CornerKernel.rawCheck f9623 t9623 c9623.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9623 : StrictCut c9623 := physical c9623 f9623 t9623 check9623
theorem check9692 : FifthStrict.CornerKernel.rawCheck f9692 t9692 c9692.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9692 : StrictCut c9692 := physical c9692 f9692 t9692 check9692
theorem check9738 : FifthStrict.CornerKernel.rawCheck f9738 t9738 c9738.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9738 : StrictCut c9738 := physical c9738 f9738 t9738 check9738
theorem check10172 : FifthStrict.CornerKernel.rawCheck f10172 t10172 c10172.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10172 : StrictCut c10172 := physical c10172 f10172 t10172 check10172
theorem check10174 : FifthStrict.CornerKernel.rawCheck f10174 t10174 c10174.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10174 : StrictCut c10174 := physical c10174 f10174 t10174 check10174
theorem check10178 : FifthStrict.CornerKernel.rawCheck f10178 t10178 c10178.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10178 : StrictCut c10178 := physical c10178 f10178 t10178 check10178
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9550
  · exact area9601
  · exact area9623
  · exact area9692
  · exact area9738
  · exact area10172
  · exact area10174
  · exact area10178
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0149
