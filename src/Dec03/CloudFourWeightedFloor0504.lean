import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0504
def c19347 : Cut := ⟨19347,[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12378143575827807,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19347 : AnnotatedLeaf := [⟨⟨24006046540962802,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14170953953429212,[5, 0, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20205895916790275,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13674697626745645,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19347 : CornerProof.Search := .done
def c19359 : Cut := ⟨19359,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-7479166181771017,-6799241983428197),(-2152720621883098,0),(-10878787173485114,-6799241983428197),(-4305441243766195,0),(-4759469388399738,-4079545190056918),(0,2152720621883097)]⟩
def f19359 : AnnotatedLeaf := [⟨⟨32960174296830950,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17873167786895466,[2, 1, 5, 12, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨9292514468868305,[9, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨11931737485333213,[9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19359 : CornerProof.Search := .done
def c19366 : Cut := ⟨19366,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f19366 : AnnotatedLeaf := [⟨⟨8351242330909511,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8498925594869343,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31428515628002556,[0, 6, 2, 7, 10, 1, 3, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23778910484146524,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t19366 : CornerProof.Search := .done
def c19370 : Cut := ⟨19370,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f19370 : AnnotatedLeaf := [⟨⟨8351242330909511,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8498925594869343,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨31428515628002556,[0, 6, 2, 7, 10, 1, 3, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23778910484146524,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t19370 : CornerProof.Search := .done
def c19401 : Cut := ⟨19401,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19401 : AnnotatedLeaf := [⟨⟨654706796632516,[7, 10, 3, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨451126007019266,[0, 6, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨19129151538872504,[0, 9, 7, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨51822609695403647,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19401 : CornerProof.Search := .done
def c19409 : Cut := ⟨19409,[(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f19409 : AnnotatedLeaf := [⟨⟨7811250719582217,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20132013752413713,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14846013849843306,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29268315716088699,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19409 : CornerProof.Search := .done
def c19429 : Cut := ⟨19429,[(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19429 : AnnotatedLeaf := [⟨⟨33081472808042666,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨16189093976021958,[0, 9, 6, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨21906626344928808,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨880400908934502,[0, 2, 10, 1, 4]⟩,.terminal⟩]
def t19429 : CornerProof.Search := .done
def c19435 : Cut := ⟨19435,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19435 : AnnotatedLeaf := [⟨⟨11603615808949323,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37186432891660746,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3884389338309785,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨19383155999008081,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t19435 : CornerProof.Search := .done
def c19446 : Cut := ⟨19446,[(58362461454234633,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19446 : AnnotatedLeaf := [⟨⟨11603615808949323,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37186432891660746,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3884389338309785,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨19383155999008081,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t19446 : CornerProof.Search := .done
def c19452 : Cut := ⟨19452,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-9842433238753423,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19452 : AnnotatedLeaf := [⟨⟨5178047754811207,[0, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21791037173065499,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31281392972124340,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13807116137926888,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19452 : CornerProof.Search := .done
def c19453 : Cut := ⟨19453,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-4843621399236970,-4574531321501583),(1359848396685639,2719696793371278),(-10618523790731403,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19453 : AnnotatedLeaf := [⟨⟨5178047754811207,[0, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21791037173065499,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31281392972124340,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13807116137926888,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19453 : CornerProof.Search := .done
def c19454 : Cut := ⟨19454,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19454 : AnnotatedLeaf := [⟨⟨28375830100115690,[0, 7, 10, 11, 4]⟩,.terminal⟩,⟨⟨1897938948538227,[0, 6, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨28535204204305017,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨13248620784969001,[2, 10, 11, 5, 12, 0]⟩,.terminal⟩]
def t19454 : CornerProof.Search := .done
def c19455 : Cut := ⟨19455,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19455 : AnnotatedLeaf := [⟨⟨5178047754811207,[0, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21791037173065499,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31281392972124340,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13807116137926888,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19455 : CornerProof.Search := .done
def c19456 : Cut := ⟨19456,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19456 : AnnotatedLeaf := [⟨⟨20596807067409341,[0, 7, 10, 11, 4]⟩,.terminal⟩,⟨⟨27857134101899989,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4611971150326995,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18991681718291608,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19456 : CornerProof.Search := .done
def c19457 : Cut := ⟨19457,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(11218749272656522,11558711371827932),(-4843621399236970,-4574531321501583),(1359848396685639,2719696793371278),(-10353860571285736,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19457 : AnnotatedLeaf := [⟨⟨5178047754811207,[0, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21791037173065499,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31281392972124340,[0, 2, 10, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13807116137926888,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t19457 : CornerProof.Search := .done
def c19459 : Cut := ⟨19459,[(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(15978218661056259,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11032693187150874,-10898148148283180),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19459 : AnnotatedLeaf := [⟨⟨2564492587526839,[0, 6, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30276707238831700,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨25519350097457753,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13697044114111643,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19459 : CornerProof.Search := .done
def c19460 : Cut := ⟨19460,[(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(15978218661056259,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10898148148283180,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19460 : AnnotatedLeaf := [⟨⟨2564492587526839,[0, 6, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30276707238831700,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨25519350097457753,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13697044114111643,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19460 : CornerProof.Search := .done
def c19461 : Cut := ⟨19461,[(58951981266903670,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19461 : AnnotatedLeaf := [⟨⟨2564492587526839,[0, 6, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30276707238831700,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨25519350097457753,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13697044114111643,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19461 : CornerProof.Search := .done
def cuts : List Cut := [c19347,c19359,c19366,c19370,c19401,c19409,c19429,c19435,c19446,c19452,c19453,c19454,c19455,c19456,c19457,c19459,c19460,c19461]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19347,t19347,c19347.box),(f19359,t19359,c19359.box),(f19366,t19366,c19366.box),(f19370,t19370,c19370.box),(f19401,t19401,c19401.box),(f19409,t19409,c19409.box),(f19429,t19429,c19429.box),(f19435,t19435,c19435.box),(f19446,t19446,c19446.box),(f19452,t19452,c19452.box),(f19453,t19453,c19453.box),(f19454,t19454,c19454.box),(f19455,t19455,c19455.box),(f19456,t19456,c19456.box),(f19457,t19457,c19457.box),(f19459,t19459,c19459.box),(f19460,t19460,c19460.box),(f19461,t19461,c19461.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19347 : FifthStrict.CornerKernel.rawCheck f19347 t19347 c19347.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19347 : StrictCut c19347 := physical c19347 f19347 t19347 check19347
theorem check19359 : FifthStrict.CornerKernel.rawCheck f19359 t19359 c19359.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19359 : StrictCut c19359 := physical c19359 f19359 t19359 check19359
theorem check19366 : FifthStrict.CornerKernel.rawCheck f19366 t19366 c19366.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19366 : StrictCut c19366 := physical c19366 f19366 t19366 check19366
theorem check19370 : FifthStrict.CornerKernel.rawCheck f19370 t19370 c19370.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19370 : StrictCut c19370 := physical c19370 f19370 t19370 check19370
theorem check19401 : FifthStrict.CornerKernel.rawCheck f19401 t19401 c19401.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19401 : StrictCut c19401 := physical c19401 f19401 t19401 check19401
theorem check19409 : FifthStrict.CornerKernel.rawCheck f19409 t19409 c19409.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19409 : StrictCut c19409 := physical c19409 f19409 t19409 check19409
theorem check19429 : FifthStrict.CornerKernel.rawCheck f19429 t19429 c19429.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19429 : StrictCut c19429 := physical c19429 f19429 t19429 check19429
theorem check19435 : FifthStrict.CornerKernel.rawCheck f19435 t19435 c19435.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19435 : StrictCut c19435 := physical c19435 f19435 t19435 check19435
theorem check19446 : FifthStrict.CornerKernel.rawCheck f19446 t19446 c19446.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19446 : StrictCut c19446 := physical c19446 f19446 t19446 check19446
theorem check19452 : FifthStrict.CornerKernel.rawCheck f19452 t19452 c19452.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19452 : StrictCut c19452 := physical c19452 f19452 t19452 check19452
theorem check19453 : FifthStrict.CornerKernel.rawCheck f19453 t19453 c19453.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19453 : StrictCut c19453 := physical c19453 f19453 t19453 check19453
theorem check19454 : FifthStrict.CornerKernel.rawCheck f19454 t19454 c19454.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19454 : StrictCut c19454 := physical c19454 f19454 t19454 check19454
theorem check19455 : FifthStrict.CornerKernel.rawCheck f19455 t19455 c19455.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19455 : StrictCut c19455 := physical c19455 f19455 t19455 check19455
theorem check19456 : FifthStrict.CornerKernel.rawCheck f19456 t19456 c19456.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19456 : StrictCut c19456 := physical c19456 f19456 t19456 check19456
theorem check19457 : FifthStrict.CornerKernel.rawCheck f19457 t19457 c19457.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19457 : StrictCut c19457 := physical c19457 f19457 t19457 check19457
theorem check19459 : FifthStrict.CornerKernel.rawCheck f19459 t19459 c19459.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19459 : StrictCut c19459 := physical c19459 f19459 t19459 check19459
theorem check19460 : FifthStrict.CornerKernel.rawCheck f19460 t19460 c19460.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19460 : StrictCut c19460 := physical c19460 f19460 t19460 check19460
theorem check19461 : FifthStrict.CornerKernel.rawCheck f19461 t19461 c19461.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19461 : StrictCut c19461 := physical c19461 f19461 t19461 check19461
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19347
  · exact area19359
  · exact area19366
  · exact area19370
  · exact area19401
  · exact area19409
  · exact area19429
  · exact area19435
  · exact area19446
  · exact area19452
  · exact area19453
  · exact area19454
  · exact area19455
  · exact area19456
  · exact area19457
  · exact area19459
  · exact area19460
  · exact area19461
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0504
