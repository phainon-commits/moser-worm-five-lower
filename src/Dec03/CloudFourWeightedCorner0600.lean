import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0600
def c32532 : Cut := ⟨32532,[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(3955300423968975,13704720999762301),(-10878787173485114,0),(-2152720621883098,0)]⟩
def f32532 : AnnotatedLeaf := [⟨⟨4316564702500235,[9, 2, 3, 1, 6, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨2834940304955987,[0, 2, 3, 1, 11, 6, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19869431484226267,[0, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨2405429918823436,[0, 2, 10, 1, 6, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42631227627422009,[0, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t32532 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) .done .done)))
def c32623 : Cut := ⟨32623,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f32623 : AnnotatedLeaf := [⟨⟨338232653864104,[0, 9, 7, 2, 3, 11, 4, 6, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨25333964740549558,[0, 9, 7, 2, 1, 11, 4, 6, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23133581551032479,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7293632702973324,[0, 9, 7, 2, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15958182389508468,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32623 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c32843 : Cut := ⟨32843,[(60131020892241743,61310060517579817),(334257733783343802,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f32843 : AnnotatedLeaf := [⟨⟨10988087457759255,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12819978489491803,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25988408048549086,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10062756620404141,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12198363421723649,[2, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t32843 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)
def c33152 : Cut := ⟨33152,[(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f33152 : AnnotatedLeaf := [⟨⟨10320976007382616,[0, 9, 2, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨112860711065062,[0, 9, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29130616608243574,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8120881984990411,[0, 9, 7, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨24372258726246270,[0, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33152 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (2,1) .done .done)) .done)
def c33158 : Cut := ⟨33158,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]⟩
def f33158 : AnnotatedLeaf := [⟨⟨14424048052345762,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4116428558228802,[0, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29270634126389909,[0, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3666036673527202,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20580446627436259,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33158 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)
def c33231 : Cut := ⟨33231,[(61310060517579817,66026219018932111),(312150740808254927,313035020527258482),(3537118876014220,4421398595017775),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33231 : AnnotatedLeaf := [⟨⟨1315308552975682,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17270344187352514,[0, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15554004787308673,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨25702022897277090,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12215913613013975,[0, 6, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t33231 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)
def c33274 : Cut := ⟨33274,[(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-9419865890036801),(1359848396685639,5439393586742556),(-2152720621883098,0)]⟩
def f33274 : AnnotatedLeaf := [⟨⟨14779728069087816,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11720837877951125,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨7261369635818782,[7, 10, 11, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨30062953820714447,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8232704634355764,[0, 9, 7, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩]
def t33274 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)
def c33294 : Cut := ⟨33294,[(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(0,2152720621883097)]⟩
def f33294 : AnnotatedLeaf := [⟨⟨5515880489028401,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6358583891181209,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9557163997371105,[0, 9, 7, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28748141600446498,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21877824059900720,[0, 9, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t33294 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done (.branch (1,0) .done .done)) .done)
def cuts : List Cut := [c32532,c32623,c32843,c33152,c33158,c33231,c33274,c33294]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32532,t32532,c32532.box),(f32623,t32623,c32623.box),(f32843,t32843,c32843.box),(f33152,t33152,c33152.box),(f33158,t33158,c33158.box),(f33231,t33231,c33231.box),(f33274,t33274,c33274.box),(f33294,t33294,c33294.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32532 : FifthStrict.CornerKernel.rawCheck f32532 t32532 c32532.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32532 : StrictCut c32532 := physical c32532 f32532 t32532 check32532
theorem check32623 : FifthStrict.CornerKernel.rawCheck f32623 t32623 c32623.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32623 : StrictCut c32623 := physical c32623 f32623 t32623 check32623
theorem check32843 : FifthStrict.CornerKernel.rawCheck f32843 t32843 c32843.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32843 : StrictCut c32843 := physical c32843 f32843 t32843 check32843
theorem check33152 : FifthStrict.CornerKernel.rawCheck f33152 t33152 c33152.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33152 : StrictCut c33152 := physical c33152 f33152 t33152 check33152
theorem check33158 : FifthStrict.CornerKernel.rawCheck f33158 t33158 c33158.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33158 : StrictCut c33158 := physical c33158 f33158 t33158 check33158
theorem check33231 : FifthStrict.CornerKernel.rawCheck f33231 t33231 c33231.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33231 : StrictCut c33231 := physical c33231 f33231 t33231 check33231
theorem check33274 : FifthStrict.CornerKernel.rawCheck f33274 t33274 c33274.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33274 : StrictCut c33274 := physical c33274 f33274 t33274 check33274
theorem check33294 : FifthStrict.CornerKernel.rawCheck f33294 t33294 c33294.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33294 : StrictCut c33294 := physical c33294 f33294 t33294 check33294
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32532
  · exact area32623
  · exact area32843
  · exact area33152
  · exact area33158
  · exact area33231
  · exact area33274
  · exact area33294
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0600
