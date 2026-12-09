import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0489
def c16932 : Cut := ⟨16932,[(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f16932 : AnnotatedLeaf := [⟨⟨5764659980962694,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨9663108836733189,[6, 2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨24408945192926019,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32220880027306032,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16932 : CornerProof.Search := .done
def c16957 : Cut := ⟨16957,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def f16957 : AnnotatedLeaf := [⟨⟨25818198520080075,[0, 9, 8, 5, 10, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12317566041239248,[0, 8, 5, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9816731582180054,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨24105097894428557,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t16957 : CornerProof.Search := .done
def c16964 : Cut := ⟨16964,[(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16964 : AnnotatedLeaf := [⟨⟨17532279504928408,[0, 8, 2, 1, 7, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨21399996945895514,[2, 10, 1, 3, 4, 0, 8]⟩,(.rotate 5 .terminal)⟩,⟨⟨23115656913169512,[2, 1, 4, 12, 9]⟩,.terminal⟩,⟨⟨10009660673934500,[0, 8, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩]
def t16964 : CornerProof.Search := .done
def c16972 : Cut := ⟨16972,[(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16972 : AnnotatedLeaf := [⟨⟨21180783087663734,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9354567019443822,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8443117933478808,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33079125997341571,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t16972 : CornerProof.Search := .done
def c17017 : Cut := ⟨17017,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f17017 : AnnotatedLeaf := [⟨⟨25311018287958556,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10810624148289747,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19963043450195978,[0, 9, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15972908151483653,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t17017 : CornerProof.Search := .done
def c17019 : Cut := ⟨17019,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17019 : AnnotatedLeaf := [⟨⟨22682558996035692,[0, 9, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13660497439200875,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨13696472913564275,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨22018064689127092,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t17019 : CornerProof.Search := .done
def c17020 : Cut := ⟨17020,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17020 : AnnotatedLeaf := [⟨⟨9915935587551810,[5, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15527193958007011,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30183958481057677,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16430506011311436,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17020 : CornerProof.Search := .done
def c17023 : Cut := ⟨17023,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17023 : AnnotatedLeaf := [⟨⟨22682558996035692,[0, 9, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13660497439200875,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨13696472913564275,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨22018064689127092,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t17023 : CornerProof.Search := .done
def c17024 : Cut := ⟨17024,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17024 : AnnotatedLeaf := [⟨⟨9915935587551810,[5, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15527193958007011,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30183958481057677,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16430506011311436,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17024 : CornerProof.Search := .done
def c17025 : Cut := ⟨17025,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17025 : AnnotatedLeaf := [⟨⟨22682558996035692,[0, 9, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13660497439200875,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨13696472913564275,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨22018064689127092,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t17025 : CornerProof.Search := .done
def c17042 : Cut := ⟨17042,[(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17042 : AnnotatedLeaf := [⟨⟨6580580656275515,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18499219079818950,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨936433830807117,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨46041360471026353,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17042 : CornerProof.Search := .done
def c17044 : Cut := ⟨17044,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f17044 : AnnotatedLeaf := [⟨⟨37373507304092540,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6663102237946848,[0, 8, 5, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9011877377861122,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19009107118027424,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t17044 : CornerProof.Search := .done
def c17049 : Cut := ⟨17049,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f17049 : AnnotatedLeaf := [⟨⟨37373507304092540,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6663102237946848,[0, 8, 5, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9011877377861122,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19009107118027424,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17049 : CornerProof.Search := .done
def c17057 : Cut := ⟨17057,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f17057 : AnnotatedLeaf := [⟨⟨3992138431761123,[0, 9, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21578094394182560,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8187143706696636,[0, 9, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38300217505287614,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17057 : CornerProof.Search := .done
def c17065 : Cut := ⟨17065,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f17065 : AnnotatedLeaf := [⟨⟨3992138431761123,[0, 9, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21578094394182560,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8187143706696636,[0, 9, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38300217505287614,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17065 : CornerProof.Search := .done
def c17074 : Cut := ⟨17074,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10320677328655329,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f17074 : AnnotatedLeaf := [⟨⟨15008558560227896,[0, 9, 5, 10, 3, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14340761564889667,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22550794286087714,[0, 5, 10, 3, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20157479626722657,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t17074 : CornerProof.Search := .done
def c17113 : Cut := ⟨17113,[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8620425795286771),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17113 : AnnotatedLeaf := [⟨⟨3033343107919265,[2, 10, 1, 11, 7, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨26143718510791831,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14150260237400618,[5, 10, 1, 11, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28730272181816220,[5, 10, 1, 11, 7, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t17113 : CornerProof.Search := .done
def c17122 : Cut := ⟨17122,[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f17122 : AnnotatedLeaf := [⟨⟨8807329584143213,[7, 0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16560999808659332,[4, 7, 12, 0, 9, 2, 8, 3, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11806226138692296,[4, 7, 0, 9, 2, 8, 3, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34883038506433093,[4, 7, 12, 0, 9, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t17122 : CornerProof.Search := .done
def cuts : List Cut := [c16932,c16957,c16964,c16972,c17017,c17019,c17020,c17023,c17024,c17025,c17042,c17044,c17049,c17057,c17065,c17074,c17113,c17122]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16932,t16932,c16932.box),(f16957,t16957,c16957.box),(f16964,t16964,c16964.box),(f16972,t16972,c16972.box),(f17017,t17017,c17017.box),(f17019,t17019,c17019.box),(f17020,t17020,c17020.box),(f17023,t17023,c17023.box),(f17024,t17024,c17024.box),(f17025,t17025,c17025.box),(f17042,t17042,c17042.box),(f17044,t17044,c17044.box),(f17049,t17049,c17049.box),(f17057,t17057,c17057.box),(f17065,t17065,c17065.box),(f17074,t17074,c17074.box),(f17113,t17113,c17113.box),(f17122,t17122,c17122.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16932 : FifthStrict.CornerKernel.rawCheck f16932 t16932 c16932.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16932 : StrictCut c16932 := physical c16932 f16932 t16932 check16932
theorem check16957 : FifthStrict.CornerKernel.rawCheck f16957 t16957 c16957.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16957 : StrictCut c16957 := physical c16957 f16957 t16957 check16957
theorem check16964 : FifthStrict.CornerKernel.rawCheck f16964 t16964 c16964.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16964 : StrictCut c16964 := physical c16964 f16964 t16964 check16964
theorem check16972 : FifthStrict.CornerKernel.rawCheck f16972 t16972 c16972.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16972 : StrictCut c16972 := physical c16972 f16972 t16972 check16972
theorem check17017 : FifthStrict.CornerKernel.rawCheck f17017 t17017 c17017.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17017 : StrictCut c17017 := physical c17017 f17017 t17017 check17017
theorem check17019 : FifthStrict.CornerKernel.rawCheck f17019 t17019 c17019.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17019 : StrictCut c17019 := physical c17019 f17019 t17019 check17019
theorem check17020 : FifthStrict.CornerKernel.rawCheck f17020 t17020 c17020.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17020 : StrictCut c17020 := physical c17020 f17020 t17020 check17020
theorem check17023 : FifthStrict.CornerKernel.rawCheck f17023 t17023 c17023.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17023 : StrictCut c17023 := physical c17023 f17023 t17023 check17023
theorem check17024 : FifthStrict.CornerKernel.rawCheck f17024 t17024 c17024.box = true := check_of_batch batchCheckOK 8 rfl
theorem area17024 : StrictCut c17024 := physical c17024 f17024 t17024 check17024
theorem check17025 : FifthStrict.CornerKernel.rawCheck f17025 t17025 c17025.box = true := check_of_batch batchCheckOK 9 rfl
theorem area17025 : StrictCut c17025 := physical c17025 f17025 t17025 check17025
theorem check17042 : FifthStrict.CornerKernel.rawCheck f17042 t17042 c17042.box = true := check_of_batch batchCheckOK 10 rfl
theorem area17042 : StrictCut c17042 := physical c17042 f17042 t17042 check17042
theorem check17044 : FifthStrict.CornerKernel.rawCheck f17044 t17044 c17044.box = true := check_of_batch batchCheckOK 11 rfl
theorem area17044 : StrictCut c17044 := physical c17044 f17044 t17044 check17044
theorem check17049 : FifthStrict.CornerKernel.rawCheck f17049 t17049 c17049.box = true := check_of_batch batchCheckOK 12 rfl
theorem area17049 : StrictCut c17049 := physical c17049 f17049 t17049 check17049
theorem check17057 : FifthStrict.CornerKernel.rawCheck f17057 t17057 c17057.box = true := check_of_batch batchCheckOK 13 rfl
theorem area17057 : StrictCut c17057 := physical c17057 f17057 t17057 check17057
theorem check17065 : FifthStrict.CornerKernel.rawCheck f17065 t17065 c17065.box = true := check_of_batch batchCheckOK 14 rfl
theorem area17065 : StrictCut c17065 := physical c17065 f17065 t17065 check17065
theorem check17074 : FifthStrict.CornerKernel.rawCheck f17074 t17074 c17074.box = true := check_of_batch batchCheckOK 15 rfl
theorem area17074 : StrictCut c17074 := physical c17074 f17074 t17074 check17074
theorem check17113 : FifthStrict.CornerKernel.rawCheck f17113 t17113 c17113.box = true := check_of_batch batchCheckOK 16 rfl
theorem area17113 : StrictCut c17113 := physical c17113 f17113 t17113 check17113
theorem check17122 : FifthStrict.CornerKernel.rawCheck f17122 t17122 c17122.box = true := check_of_batch batchCheckOK 17 rfl
theorem area17122 : StrictCut c17122 := physical c17122 f17122 t17122 check17122
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16932
  · exact area16957
  · exact area16964
  · exact area16972
  · exact area17017
  · exact area17019
  · exact area17020
  · exact area17023
  · exact area17024
  · exact area17025
  · exact area17042
  · exact area17044
  · exact area17049
  · exact area17057
  · exact area17065
  · exact area17074
  · exact area17113
  · exact area17122
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0489
