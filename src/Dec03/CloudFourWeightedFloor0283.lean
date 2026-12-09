import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0283
def c15887 : Cut := ⟨15887,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]⟩
def f15887 : AnnotatedLeaf := [⟨⟨36643829480779953,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31998918786605588,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨3414845770542394,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t15887 : CornerProof.Search := .done
def c15890 : Cut := ⟨15890,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15890 : AnnotatedLeaf := [⟨⟨36096872133894607,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18163852156469733,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17796869747563594,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15890 : CornerProof.Search := .done
def c15892 : Cut := ⟨15892,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15892 : AnnotatedLeaf := [⟨⟨34525232525187052,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8136080012436921,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29396281500303962,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t15892 : CornerProof.Search := .done
def c15899 : Cut := ⟨15899,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]⟩
def f15899 : AnnotatedLeaf := [⟨⟨14771743958324969,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38257820618353152,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19028029461249814,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t15899 : CornerProof.Search := .done
def c15905 : Cut := ⟨15905,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f15905 : AnnotatedLeaf := [⟨⟨22069435074337954,[0, 9, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3032114525940919,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨46956044437649062,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15905 : CornerProof.Search := .done
def c15916 : Cut := ⟨15916,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f15916 : AnnotatedLeaf := [⟨⟨44766842524347194,[0, 6, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨3822699891482492,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨23468051622098248,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩]
def t15916 : CornerProof.Search := .done
def c15917 : Cut := ⟨15917,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15917 : AnnotatedLeaf := [⟨⟨29981288253278996,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30625682526696380,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11450623257952559,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15917 : CornerProof.Search := .done
def c15922 : Cut := ⟨15922,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15922 : AnnotatedLeaf := [⟨⟨3498563007370162,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37730534057364151,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30828496973193622,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15922 : CornerProof.Search := .done
def c15948 : Cut := ⟨15948,[(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-12035434776279662,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15948 : AnnotatedLeaf := [⟨⟨2193874443220414,[0, 6, 7, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨53322076562038002,[0, 6, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨16541643032669518,[0, 6, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t15948 : CornerProof.Search := .done
def c15967 : Cut := ⟨15967,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15967 : AnnotatedLeaf := [⟨⟨20432336761939275,[0, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9237956133600082,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42387301142388577,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15967 : CornerProof.Search := .done
def c15971 : Cut := ⟨15971,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15971 : AnnotatedLeaf := [⟨⟨41605953412464778,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6489907126933076,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23961733498530080,[0, 9, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩]
def t15971 : CornerProof.Search := .done
def c15973 : Cut := ⟨15973,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15973 : AnnotatedLeaf := [⟨⟨34500151150199894,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨30545701654358912,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7011741233369129,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15973 : CornerProof.Search := .done
def c15975 : Cut := ⟨15975,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15975 : AnnotatedLeaf := [⟨⟨39213853500020013,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨28967004076372935,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3876736461534986,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15975 : CornerProof.Search := .done
def c15978 : Cut := ⟨15978,[(60720540704910780,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15978 : AnnotatedLeaf := [⟨⟨45621353184510712,[0, 9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6206802567733252,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20229438285683971,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t15978 : CornerProof.Search := .done
def c15988 : Cut := ⟨15988,[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15988 : AnnotatedLeaf := [⟨⟨749018080803347,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨29910392083612667,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41398183873511920,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t15988 : CornerProof.Search := .done
def c16006 : Cut := ⟨16006,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f16006 : AnnotatedLeaf := [⟨⟨32515291464332015,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10529480358810769,[0, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29012822214785150,[0, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t16006 : CornerProof.Search := .done
def c16035 : Cut := ⟨16035,[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16035 : AnnotatedLeaf := [⟨⟨5772669254597604,[4, 0, 9, 2, 7, 1, 11]⟩,.terminal⟩,⟨⟨10139711454642912,[4, 0, 2, 7, 10, 1, 11]⟩,.terminal⟩,⟨⟨56145213328687419,[4, 0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16035 : CornerProof.Search := .done
def c16070 : Cut := ⟨16070,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f16070 : AnnotatedLeaf := [⟨⟨7446869661878441,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨35898838554043179,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨28711885822006315,[6, 2, 10, 1, 11, 5, 4, 0, 9]⟩,.terminal⟩]
def t16070 : CornerProof.Search := .done
def cuts : List Cut := [c15887,c15890,c15892,c15899,c15905,c15916,c15917,c15922,c15948,c15967,c15971,c15973,c15975,c15978,c15988,c16006,c16035,c16070]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15887,t15887,c15887.box),(f15890,t15890,c15890.box),(f15892,t15892,c15892.box),(f15899,t15899,c15899.box),(f15905,t15905,c15905.box),(f15916,t15916,c15916.box),(f15917,t15917,c15917.box),(f15922,t15922,c15922.box),(f15948,t15948,c15948.box),(f15967,t15967,c15967.box),(f15971,t15971,c15971.box),(f15973,t15973,c15973.box),(f15975,t15975,c15975.box),(f15978,t15978,c15978.box),(f15988,t15988,c15988.box),(f16006,t16006,c16006.box),(f16035,t16035,c16035.box),(f16070,t16070,c16070.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15887 : FifthStrict.CornerKernel.rawCheck f15887 t15887 c15887.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15887 : StrictCut c15887 := physical c15887 f15887 t15887 check15887
theorem check15890 : FifthStrict.CornerKernel.rawCheck f15890 t15890 c15890.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15890 : StrictCut c15890 := physical c15890 f15890 t15890 check15890
theorem check15892 : FifthStrict.CornerKernel.rawCheck f15892 t15892 c15892.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15892 : StrictCut c15892 := physical c15892 f15892 t15892 check15892
theorem check15899 : FifthStrict.CornerKernel.rawCheck f15899 t15899 c15899.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15899 : StrictCut c15899 := physical c15899 f15899 t15899 check15899
theorem check15905 : FifthStrict.CornerKernel.rawCheck f15905 t15905 c15905.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15905 : StrictCut c15905 := physical c15905 f15905 t15905 check15905
theorem check15916 : FifthStrict.CornerKernel.rawCheck f15916 t15916 c15916.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15916 : StrictCut c15916 := physical c15916 f15916 t15916 check15916
theorem check15917 : FifthStrict.CornerKernel.rawCheck f15917 t15917 c15917.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15917 : StrictCut c15917 := physical c15917 f15917 t15917 check15917
theorem check15922 : FifthStrict.CornerKernel.rawCheck f15922 t15922 c15922.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15922 : StrictCut c15922 := physical c15922 f15922 t15922 check15922
theorem check15948 : FifthStrict.CornerKernel.rawCheck f15948 t15948 c15948.box = true := check_of_batch batchCheckOK 8 rfl
theorem area15948 : StrictCut c15948 := physical c15948 f15948 t15948 check15948
theorem check15967 : FifthStrict.CornerKernel.rawCheck f15967 t15967 c15967.box = true := check_of_batch batchCheckOK 9 rfl
theorem area15967 : StrictCut c15967 := physical c15967 f15967 t15967 check15967
theorem check15971 : FifthStrict.CornerKernel.rawCheck f15971 t15971 c15971.box = true := check_of_batch batchCheckOK 10 rfl
theorem area15971 : StrictCut c15971 := physical c15971 f15971 t15971 check15971
theorem check15973 : FifthStrict.CornerKernel.rawCheck f15973 t15973 c15973.box = true := check_of_batch batchCheckOK 11 rfl
theorem area15973 : StrictCut c15973 := physical c15973 f15973 t15973 check15973
theorem check15975 : FifthStrict.CornerKernel.rawCheck f15975 t15975 c15975.box = true := check_of_batch batchCheckOK 12 rfl
theorem area15975 : StrictCut c15975 := physical c15975 f15975 t15975 check15975
theorem check15978 : FifthStrict.CornerKernel.rawCheck f15978 t15978 c15978.box = true := check_of_batch batchCheckOK 13 rfl
theorem area15978 : StrictCut c15978 := physical c15978 f15978 t15978 check15978
theorem check15988 : FifthStrict.CornerKernel.rawCheck f15988 t15988 c15988.box = true := check_of_batch batchCheckOK 14 rfl
theorem area15988 : StrictCut c15988 := physical c15988 f15988 t15988 check15988
theorem check16006 : FifthStrict.CornerKernel.rawCheck f16006 t16006 c16006.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16006 : StrictCut c16006 := physical c16006 f16006 t16006 check16006
theorem check16035 : FifthStrict.CornerKernel.rawCheck f16035 t16035 c16035.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16035 : StrictCut c16035 := physical c16035 f16035 t16035 check16035
theorem check16070 : FifthStrict.CornerKernel.rawCheck f16070 t16070 c16070.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16070 : StrictCut c16070 := physical c16070 f16070 t16070 check16070
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15887
  · exact area15890
  · exact area15892
  · exact area15899
  · exact area15905
  · exact area15916
  · exact area15917
  · exact area15922
  · exact area15948
  · exact area15967
  · exact area15971
  · exact area15973
  · exact area15975
  · exact area15978
  · exact area15988
  · exact area16006
  · exact area16035
  · exact area16070
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0283
