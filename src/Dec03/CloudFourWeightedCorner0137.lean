import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0137
def c32907 : Cut := ⟨32907,[(56593902016227524,61310060517579817),(330720614907329582,332489174345336692),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-538180155470775,0),(-14958332363542032,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f32907 : AnnotatedLeaf := [⟨⟨13723077960073838,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23926393644167713,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨21933738086743173,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12474384346943211,[9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t32907 : CornerProof.Search := (.branch (1,3) .done .done)
def c32930 : Cut := ⟨32930,[(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f32930 : AnnotatedLeaf := [⟨⟨16930846994770638,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4016655231506855,[0, 9, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23466676498441680,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27643415313208761,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 3 true) .terminal .terminal))⟩]
def t32930 : CornerProof.Search := (.branch (2,3) .done .done)
def c33076 : Cut := ⟨33076,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33076 : AnnotatedLeaf := [⟨⟨20996681318035597,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22443480712726879,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3022631025989587,[0, 9, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25594800981175871,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33076 : CornerProof.Search := (.branch (1,0) .done .done)
def c33192 : Cut := ⟨33192,[(62489100142917890,63668139768255964),(337794852659358022,338236992518859799),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33192 : AnnotatedLeaf := [⟨⟨30810853208119374,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10681465810893155,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23174892962327958,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7390382056587446,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33192 : CornerProof.Search := (.branch (2,0) .done .done)
def c33204 : Cut := ⟨33204,[(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f33204 : AnnotatedLeaf := [⟨⟨39460365123297149,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14776540529357954,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8850110457146577,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8970577928126254,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33204 : CornerProof.Search := (.branch (2,0) .done .done)
def c33207 : Cut := ⟨33207,[(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-12916323731298583,-10906665536042447),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f33207 : AnnotatedLeaf := [⟨⟨28379815345791367,[0, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4524888327477949,[0, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16461497638680677,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22691392725977941,[0, 9, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t33207 : CornerProof.Search := (.branch (2,1) .done .done)
def c33259 : Cut := ⟨33259,[(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8717189056016543),(0,5439393586742556),(-2152720621883098,0)]⟩
def f33259 : AnnotatedLeaf := [⟨⟨14304544193147106,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22444069351212575,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6612372682937831,[0, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28696607810630423,[7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t33259 : CornerProof.Search := (.branch (0,3) .done .done)
def c33276 : Cut := ⟨33276,[(66026219018932111,66615738831601147),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-10564919425950648,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33276 : AnnotatedLeaf := [⟨⟨2962771704721141,[2, 7, 10, 3, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨26025117213407665,[0, 9, 2, 7, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18282629823094256,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24787075296704871,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33276 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c32907,c32930,c33076,c33192,c33204,c33207,c33259,c33276]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32907,t32907,c32907.box),(f32930,t32930,c32930.box),(f33076,t33076,c33076.box),(f33192,t33192,c33192.box),(f33204,t33204,c33204.box),(f33207,t33207,c33207.box),(f33259,t33259,c33259.box),(f33276,t33276,c33276.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32907 : FifthStrict.CornerKernel.rawCheck f32907 t32907 c32907.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32907 : StrictCut c32907 := physical c32907 f32907 t32907 check32907
theorem check32930 : FifthStrict.CornerKernel.rawCheck f32930 t32930 c32930.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32930 : StrictCut c32930 := physical c32930 f32930 t32930 check32930
theorem check33076 : FifthStrict.CornerKernel.rawCheck f33076 t33076 c33076.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33076 : StrictCut c33076 := physical c33076 f33076 t33076 check33076
theorem check33192 : FifthStrict.CornerKernel.rawCheck f33192 t33192 c33192.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33192 : StrictCut c33192 := physical c33192 f33192 t33192 check33192
theorem check33204 : FifthStrict.CornerKernel.rawCheck f33204 t33204 c33204.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33204 : StrictCut c33204 := physical c33204 f33204 t33204 check33204
theorem check33207 : FifthStrict.CornerKernel.rawCheck f33207 t33207 c33207.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33207 : StrictCut c33207 := physical c33207 f33207 t33207 check33207
theorem check33259 : FifthStrict.CornerKernel.rawCheck f33259 t33259 c33259.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33259 : StrictCut c33259 := physical c33259 f33259 t33259 check33259
theorem check33276 : FifthStrict.CornerKernel.rawCheck f33276 t33276 c33276.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33276 : StrictCut c33276 := physical c33276 f33276 t33276 check33276
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32907
  · exact area32930
  · exact area33076
  · exact area33192
  · exact area33204
  · exact area33207
  · exact area33259
  · exact area33276
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0137
